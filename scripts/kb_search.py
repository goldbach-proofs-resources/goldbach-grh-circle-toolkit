#!/usr/bin/env python3
"""One offline search over everything this toolkit knows.

Without this tool, an agent has to know which of several separate tools to ask:
`tool_catalog.py --query` for kits and tools, `lemma_index.py` for Lean
theorems, `lit_index.py` for literature, `route_barriers.py` for known dead
ends. The recorded task attempts under `docs/attempts/` had no search at all.
This tool asks all of them at once and prints the best matches from each
source, in this order:

  attempts    recorded task attempts: what was tried, where it stopped, why
  barriers    known route barriers (toolkit list and imported external ledgers)
  catalog     kits, tools, documents and experiments in the tool catalog
  lemmas      public Lean theorems of the toolkit (kits and examples)
  literature  papers and frontier tools in docs/literature/index.d

Dead ends come first, so an agent sees what already failed before it reads
what might help.

Every hit carries a `trust` label that says how far to rely on it:

  lean        machine-checked by Lean in CI
  audited     literature entry with a recorded pen-and-paper audit status
  tool        toolkit script or experiment: tested code, not a mathematical claim
  notes       toolkit write-up (attempt, barrier note, guide): read it, not machine-checked
  unrefereed  imported external ledger: a pointer to read, not a verdict

Ranking is BM25 over each source separately, with titles and ids weighted
above summaries and summaries above body text. English words are lowercased
and split at camelCase, underscores, dots and hyphens; Chinese text is
matched by character pairs, so queries in either language work.
`--goal "<Lean statement>"` ranks the Lean theorems with
`lemma_index.related` (statement shape and shared constants) instead.

Attempt write-ups may start with an optional metadata block that this tool
reads (see docs/tooling/KB_SEARCH.md); without one, the task id, status,
one-line conclusion, kits and barriers mentioned are extracted from the text.

Standard library only; no network. Run from anywhere: `--root` defaults to
this checkout.

  python scripts/kb_search.py "large sieve"
  python scripts/kb_search.py 奇偶 障碍 --source attempts --source barriers
  python scripts/kb_search.py --goal "∀ q : ℕ, 0 < q → ..." --source lemmas
  python scripts/kb_search.py --stats
  python scripts/kb_search.py --check-attempts
"""

from __future__ import annotations

import argparse
import json
import math
import re
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS.parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

SOURCES = ("attempts", "barriers", "catalog", "lemmas", "literature")
SOURCE_TITLES = {
    "attempts": "recorded task attempts (what was tried and where it stopped)",
    "barriers": "known route barriers",
    "catalog": "kits, tools and documents in the tool catalog",
    "lemmas": "public Lean theorems",
    "literature": "papers and frontier tools",
}
TRUST_LEVELS = ("lean", "audited", "tool", "notes", "unrefereed")

# Optional metadata block at the top of an attempt write-up.
ATTEMPT_KEYS = ("task", "outcome", "route", "blocker", "kits", "barriers")
ATTEMPT_LIST_KEYS = ("kits", "barriers")
OUTCOMES = ("proved", "partial", "blocked", "refuted", "bad-statement", "abandoned", "open")

STOP = frozenset(
    "a an and are as at be by for from in into is it of on or that the this to with we our "
    "its via not no".split()
)
WORD = re.compile(r"[A-Za-z][A-Za-z0-9]*|[0-9]+(?:\.[0-9]+)?")
CAMEL = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|[0-9]+")
CJK = re.compile(r"[㐀-䶿一-鿿]+")
TASK_ID = re.compile(r"\bL-[a-z0-9]+(?:-[a-z0-9]+)+")
BARRIER_ID = re.compile(r"\bB[0-9]{2}(?:-[a-z0-9]+)+")
DATE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}$")
MD_LINK = re.compile(r"\]\(([^)\s]+\.md)\)")
MARKUP = re.compile(r"[*`>#]+")
SUMMARY_HEADING = re.compile(r"^#{1,4}\s.*(一句话|结论|摘要|Summary|summary|TL;DR|Conclusion|conclusion)")
STATUS_LINE = re.compile(r"^>\s*\**\s*(状态|Status|status)\s*\**\s*[:：]\s*(.+)$")
MODULE_DOC = re.compile(r"/-!(.*?)-/", re.S)
SKIP_LINE = re.compile(r"^(Date|日期|Author|作者|Model|Companion|Status as of)\b")
BOLD_FIELD = re.compile(r"^\*\*[^*]{1,40}\*\*\s*[:：]")

# BM25 parameters and field weights.
K1, B = 1.2, 0.75
W_TITLE, W_SUMMARY, W_BODY = 3, 2, 1
EXACT_ID_BONUS = 100.0
ID_SUBSTRING_BONUS = 5.0


def _stem(word: str) -> str:
    if len(word) > 4 and word.endswith("ies"):
        return word[:-3] + "y"
    if len(word) > 3 and word.endswith("s") and not word.endswith(("ss", "us", "is")):
        return word[:-1]
    return word


def tokens(text: str) -> list[str]:
    """Search terms of a text: English words (with camelCase parts) and Chinese character pairs."""
    out: list[str] = []
    for word in WORD.findall(text):
        low = word.lower()
        if low not in STOP:
            out.append(_stem(low))
        parts = CAMEL.findall(word)
        if len(parts) > 1:
            out.extend(_stem(p.lower()) for p in parts if len(p) > 1 and p.lower() not in STOP)
    for run in CJK.findall(text):
        if len(run) == 1:
            out.append(run)
        else:
            out.extend(run[i:i + 2] for i in range(len(run) - 1))
    return out


@dataclass
class Doc:
    source: str
    id: str
    title: str
    summary: str
    path: str
    trust: str
    extra: dict = field(default_factory=dict)
    terms: Counter = field(default_factory=Counter)
    length: int = 0

    def add(self, text: str, weight: int) -> None:
        for t in tokens(text):
            self.terms[t] += weight
        self.length = sum(self.terms.values())


def _text(value) -> str:
    """Flatten a JSON value into searchable text."""
    if value is None or isinstance(value, bool):
        return ""
    if isinstance(value, (str, int, float)):
        return str(value)
    if isinstance(value, dict):
        return " ".join(_text(v) for v in value.values())
    if isinstance(value, (list, tuple)):
        return " ".join(_text(v) for v in value)
    return ""


def _rel(path: Path, root: Path) -> str:
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def _one_line(text: str) -> str:
    return " ".join(MARKUP.sub("", text).split())


# ---------------------------------------------------------------- catalog

def load_catalog(root: Path) -> list[Doc]:
    import tool_catalog

    docs = []
    for e in tool_catalog.load_merged_entries(root):
        kind = e.get("kind", "")
        trust = {"lean": "lean", "cli": "tool", "experiment": "tool"}.get(kind, "notes")
        d = Doc("catalog", e["id"], e["id"], e.get("summary", ""), e.get("path", ""), trust,
                extra={"kind": kind, "stage": e.get("stage", "")})
        d.add(e["id"], W_TITLE)
        d.add(e.get("summary", ""), W_SUMMARY)
        d.add(" ".join(_text(e.get(k)) for k in ("stage", "kind", "path", "references", "related_docs",
                                                  "output", "requires")), W_BODY)
        path = root / e.get("path", "")
        if kind == "lean" and path.suffix == ".lean" and path.is_file():
            m = MODULE_DOC.search(path.read_text(encoding="utf-8", errors="replace"))
            if m:
                lines = [ln.strip() for ln in m.group(1).strip().splitlines()]
                heading = next((ln.lstrip("# ") for ln in lines if ln.startswith("#")), "")
                if heading:
                    d.extra["heading"] = heading
                    d.add(heading, W_TITLE)
                d.add(" ".join(lines), W_BODY)
        docs.append(d)
    return docs


# ---------------------------------------------------------------- literature

def load_literature(root: Path) -> list[Doc]:
    import lit_index

    docs = []
    for e in lit_index.load_entries(root):
        audit = (e.get("audit") or {}).get("status") if isinstance(e.get("audit"), dict) else None
        digest = root / "docs" / "literature" / "digests" / f"{e['id']}.md"
        path = digest if digest.is_file() else root / "docs" / "literature" / "index.d" / f"{e['id']}.json"
        title = e.get("title", e["id"])
        d = Doc("literature", e["id"], title, e.get("one_line_takeaway", ""), _rel(path, root),
                "audited" if audit else "notes",
                extra={"year": e.get("year"), "track": e.get("track"), "audit": audit,
                       "authors": e.get("authors") or []})
        d.add(" ".join([e["id"], title, _text(e.get("title_alt"))]), W_TITLE)
        d.add(" ".join([e.get("one_line_takeaway", ""), _text(e.get("key_results"))]), W_SUMMARY)
        d.add(" ".join(_text(e.get(k)) for k in ("taxonomy", "authors", "venue", "abstract",
                                                  "toolkit_relevance", "limitations")), W_BODY)
        docs.append(d)
    return docs


# ---------------------------------------------------------------- barriers

def load_barriers(root: Path) -> list[Doc]:
    import route_barriers

    docs = []
    db = root / "docs" / "route_barriers_2026.json"
    rows = route_barriers.load_entries(db) if db.is_file() else []
    shard_dir = root / "docs" / "route_barriers.d"
    rows += route_barriers.load_shards(shard_dir) if shard_dir.is_dir() else []
    for e in rows:
        external = e.get("source") not in (None, route_barriers.TOOLKIT_SOURCE)
        title = e.get("title", e.get("id", ""))
        summary = e.get("summary") or e.get("claim") or ""
        path = e.get("url") if external and e.get("url") else _rel(db, root)
        d = Doc("barriers", str(e.get("id", "")), title, summary, path,
                "unrefereed" if external or e.get("refereed") is False else "notes",
                extra={"status": e.get("status"), "category": e.get("category"),
                       "source": e.get("source") or route_barriers.TOOLKIT_SOURCE})
        d.add(" ".join([str(e.get("id", "")), title]), W_TITLE)
        d.add(" ".join([summary, _text(e.get("quantitative_barrier")), _text(e.get("open"))]), W_SUMMARY)
        d.add(" ".join(_text(e.get(k)) for k in ("tags", "terms", "category", "section", "evidence",
                                                  "status", "notes", "escape")), W_BODY)
        docs.append(d)
    return docs


# ---------------------------------------------------------------- attempts

def front_matter(text: str) -> tuple[dict, list[str]]:
    """The optional metadata block at the top of an attempt write-up, and any problems in it."""
    if not text.startswith("---\n"):
        return {}, []
    end = text.find("\n---\n", 4)
    if end < 0:
        return {}, ["metadata block opened with --- but never closed"]
    meta: dict = {}
    problems = []
    for n, line in enumerate(text[4:end].splitlines(), start=2):
        if not line.strip():
            continue
        key, sep, value = line.partition(":")
        key, value = key.strip(), value.strip()
        if not sep or key not in ATTEMPT_KEYS:
            problems.append(f"line {n}: unknown key {key!r} (allowed: {', '.join(ATTEMPT_KEYS)})")
            continue
        if key in ATTEMPT_LIST_KEYS:
            meta[key] = [v.strip() for v in value.strip("[]").split(",") if v.strip()]
        else:
            meta[key] = value
    if "outcome" in meta and meta["outcome"] not in OUTCOMES:
        problems.append(f"outcome {meta['outcome']!r} is not one of {', '.join(OUTCOMES)}")
    return meta, problems


def _attempt_key(target: Path, attempts_dir: Path) -> str:
    """The attempt a linked path belongs to: `<stem>` for `<stem>.md`, `<dir>` for anything in `<dir>/`."""
    try:
        rel = target.resolve().relative_to(attempts_dir.resolve())
    except ValueError:
        return ""
    if len(rel.parts) == 1:
        return rel.stem if rel.suffix == ".md" and rel.name != "README.md" else ""
    return rel.parts[0] if rel.parts[0] != "index.d" else ""


def _index_rows(attempts_dir: Path) -> dict[str, dict]:
    """Rows of the frozen README table and the index.d cards, keyed by the attempt they link to."""
    files = [attempts_dir / "README.md"] + sorted(
        p for p in (attempts_dir / "index.d").glob("*.md") if p.name != "README.md")
    rows: dict[str, dict] = {}
    for f in files:
        if not f.is_file():
            continue
        for line in f.read_text(encoding="utf-8", errors="replace").splitlines():
            cells = [c.strip() for c in line.strip().strip("|").split("|")]
            if len(cells) < 4 or not DATE.match(cells[0]):
                continue
            link = MD_LINK.search(cells[-1])
            key = _attempt_key(f.parent / link.group(1), attempts_dir) if link else ""
            row = {"date": cells[0], "task": cells[1], "status": " | ".join(cells[2:-1]), "card": f}
            rows[key or f.stem] = row
    return rows


def _summary_paragraph(lines: list[str]) -> str:
    for i, line in enumerate(lines):
        if SUMMARY_HEADING.match(line):
            para = []
            for nxt in lines[i + 1:]:
                if nxt.startswith("#"):
                    break
                if not nxt.strip() or nxt.strip() == "---":
                    if para:
                        break
                    continue
                if nxt.lstrip().startswith(("|", "```", "<!--")):
                    continue
                para.append(nxt.strip())
            if para:
                return _one_line(" ".join(para))
    for line in lines:
        s = line.strip()
        if (s and not s.startswith(("#", ">", "|", "---", "```", "<!--"))
                and not SKIP_LINE.match(_one_line(s)) and not BOLD_FIELD.match(s)):
            return _one_line(s)
    return ""


def _attempt_units(attempts_dir: Path) -> list[tuple[str, Path | None, list[Path]]]:
    """(id, write-up or None, companion folders) for every attempt.

    A write-up is a top-level `<id>.md`. Its companion folders are `<id>/` and any folder it links to.
    A folder that no write-up claims is an attempt of its own; its README.md, if any, is the write-up."""
    notes = sorted(p for p in attempts_dir.glob("*.md") if p.name != "README.md")
    folders = {p.name: p for p in attempts_dir.iterdir() if p.is_dir() and p.name != "index.d"}
    claimed: set[str] = set()
    units = []
    for f in notes:
        text = f.read_text(encoding="utf-8", errors="replace")
        linked = {_attempt_key(f.parent / m.group(1), attempts_dir)
                  for m in re.finditer(r"\]\(([^)\s#]+)", text)}
        names = sorted(n for n in ({f.stem} | linked) if n in folders)
        claimed.update(names)
        units.append((f.stem, f, [folders[n] for n in names]))
    for name, folder in sorted(folders.items()):
        if name not in claimed:
            readme = folder / "README.md"
            units.append((name, readme if readme.is_file() else None, [folder]))
    return units


def load_attempts(root: Path, kit_ids: set[str] | None = None) -> list[Doc]:
    attempts_dir = root / "docs" / "attempts"
    if not attempts_dir.is_dir():
        return []
    rows = _index_rows(attempts_dir)
    ids = sorted((i for i in (kit_ids or set()) if len(i) >= 5), key=len, reverse=True)
    id_re = re.compile(r"\b(" + "|".join(map(re.escape, ids)) + r")\b") if ids else None
    docs = []
    for key, note, folders in _attempt_units(attempts_dir):
        text = note.read_text(encoding="utf-8", errors="replace") if note else ""
        meta, _ = front_matter(text)
        body = text[text.find("\n---\n", 4) + 5:] if meta else text
        lines = body.splitlines()
        row = rows.pop(key, {})
        title = next((_one_line(ln) for ln in lines if ln.startswith("# ")), "") or _one_line(row.get("task", "")) or key
        status_line = next((STATUS_LINE.match(ln).group(2) for ln in lines if STATUS_LINE.match(ln)), "")
        status = _one_line(row.get("status") or status_line)
        side = sorted(p for folder in folders for p in folder.rglob("*") if p.is_file() and p != note)
        side_text = " ".join(p.read_text(encoding="utf-8", errors="replace") for p in side if p.suffix == ".md")
        full = " ".join([body, side_text, " ".join(p.stem for p in side)])
        task = meta.get("task") or next(iter(TASK_ID.findall(row.get("task", "") + " " + body)), "")
        kits = meta.get("kits") or (sorted(set(id_re.findall(full))) if id_re else [])
        barriers = meta.get("barriers") or sorted(set(BARRIER_ID.findall(full)))
        summary = meta.get("blocker") or _summary_paragraph(lines)
        path = note if note else (folders[0] if folders else attempts_dir)
        d = Doc("attempts", key, title, summary, _rel(path, root), "notes",
                extra={"date": key[:10] if DATE.match(key[:10]) else row.get("date", ""),
                       "task": task, "status": status, "outcome": meta.get("outcome", ""),
                       "route": meta.get("route", ""), "kits": kits, "barriers": barriers,
                       "files": [_rel(p, root) for p in side], "metadata": bool(meta)})
        d.add(" ".join([key, title, task, meta.get("route", ""), row.get("task", "")]), W_TITLE)
        d.add(" ".join([summary, status, meta.get("outcome", "")]), W_SUMMARY)
        d.add(" ".join([full, " ".join(kits), " ".join(barriers)]), W_BODY)
        docs.append(d)
    for key, row in rows.items():  # an index row whose write-up is missing
        d = Doc("attempts", key, _one_line(row["task"]), "", _rel(row["card"], root), "notes",
                extra={"date": row["date"], "task": next(iter(TASK_ID.findall(row["task"])), ""),
                       "status": _one_line(row["status"]), "outcome": "", "route": "", "kits": [],
                       "barriers": [], "files": [], "metadata": False})
        d.add(" ".join([key, row["task"]]), W_TITLE)
        d.add(row["status"], W_SUMMARY)
        docs.append(d)
    return docs


def check_attempts(root: Path) -> list[str]:
    """Problems in the optional metadata blocks of attempt write-ups."""
    problems = []
    attempts_dir = root / "docs" / "attempts"
    if not attempts_dir.is_dir():
        return problems
    for _, f, _ in _attempt_units(attempts_dir):
        if f is None:
            continue
        _, issues = front_matter(f.read_text(encoding="utf-8", errors="replace"))
        problems += [f"{_rel(f, root)}: {p}" for p in issues]
    return problems


# ---------------------------------------------------------------- lemmas

def build_lemma_index(root: Path, prebuilt: Path | None = None) -> dict:
    import lemma_index

    if prebuilt is not None:
        return lemma_index.load(prebuilt)
    return lemma_index.build(root, profile="toolkit")


def load_lemmas(index: dict) -> list[Doc]:
    mods = index["modules"]
    docs = []
    for d in index["decls"]:
        if d.get("private") or d.get("kind") not in ("theorem", "refutation"):
            continue
        m = mods[d["module"]]
        short = d["name"].split(".")[-1]
        doc = Doc("lemmas", d["name"], d["name"], d["statement"], f"{m['path']}:{d['line']}", "lean",
                  extra={"module": m["name"], "line": d["line"], "kind": d.get("kind"),
                         "tags": d.get("tags", []), "demo": m["name"].split(".")[0] == "Examples"})
        doc.add(short, W_TITLE)
        doc.add(" ".join([d["name"], m["name"]]), W_SUMMARY)
        doc.add(d["statement"], W_BODY)
        docs.append(doc)
    return docs


# ---------------------------------------------------------------- ranking

class Bm25:
    def __init__(self, docs: list[Doc]):
        self.docs = docs
        self.postings: dict[str, list[tuple[int, int]]] = {}
        for i, d in enumerate(docs):
            for t, tf in d.terms.items():
                self.postings.setdefault(t, []).append((i, tf))
        self.avgdl = (sum(d.length for d in docs) / len(docs)) if docs else 0.0

    def search(self, query: str) -> list[tuple[float, Doc]]:
        qterms = list(dict.fromkeys(tokens(query)))
        if not qterms or not self.docs:
            return []
        n = len(self.docs)
        scores: dict[int, float] = {}
        matched: dict[int, int] = {}
        for t in qterms:
            post = self.postings.get(t)
            if not post:
                continue
            idf = math.log(1 + (n - len(post) + 0.5) / (len(post) + 0.5))
            for i, tf in post:
                dl = self.docs[i].length or 1
                scores[i] = scores.get(i, 0.0) + idf * tf * (K1 + 1) / (tf + K1 * (1 - B + B * dl / self.avgdl))
                matched[i] = matched.get(i, 0) + 1
        q = query.strip().casefold()
        out = []
        for i, s in scores.items():
            d = self.docs[i]
            s *= 0.5 + 0.5 * matched[i] / len(qterms)  # prefer documents that match more of the query
            did = d.id.casefold()
            if q and did == q:
                s += EXACT_ID_BONUS
            elif len(q) >= 4 and q in did:
                s += ID_SUBSTRING_BONUS
            out.append((s, d))
        out.sort(key=lambda sd: (-sd[0], sd[1].id))
        return out


# ---------------------------------------------------------------- driver

def load_sources(root: Path, sources: tuple[str, ...], lemma_index_path: Path | None = None,
                 warn=print) -> dict[str, list[Doc]]:
    loaded: dict[str, list[Doc]] = {}
    catalog = None
    if "catalog" in sources or "attempts" in sources:
        catalog = load_catalog(root)
    for s in sources:
        try:
            if s == "catalog":
                loaded[s] = catalog or []
            elif s == "attempts":
                loaded[s] = load_attempts(root, {d.id for d in catalog or [] if d.extra.get("kind") == "lean"})
            elif s == "literature":
                loaded[s] = load_literature(root)
            elif s == "barriers":
                loaded[s] = load_barriers(root)
            elif s == "lemmas":
                loaded[s] = load_lemmas(build_lemma_index(root, lemma_index_path))
        except Exception as exc:  # one broken source must not hide the others
            warn(f"kb_search: skipping {s}: {type(exc).__name__}: {exc}")
            loaded[s] = []
    return loaded


def goal_hits(root: Path, goal: str, limit: int, lemma_index_path: Path | None) -> list[tuple[float, Doc]]:
    import lemma_index

    index = build_lemma_index(root, lemma_index_path)
    by_name = {d.id: d for d in load_lemmas(index)}
    groups = lemma_index.related(index, statement=goal, limit=limit)
    out = []
    for score, c, shared in (groups[0]["hits"] if groups else []):
        doc = by_name.get(c["name"])
        if doc is not None:
            doc.extra["shared"] = list(shared)
            out.append((float(score), doc))
    return out


def hit_record(score: float, d: Doc) -> dict:
    rec = {"id": d.id, "title": d.title, "summary": d.summary, "path": d.path, "trust": d.trust,
           "score": round(score, 3)}
    rec.update({k: v for k, v in d.extra.items() if v not in (None, "", [])})
    return rec


def run_search(root: Path, query: str, sources: tuple[str, ...], limit: int, goal: str | None = None,
               lemma_index_path: Path | None = None, warn=print) -> dict:
    text_query = query or (" ".join(re.findall(r"[A-Za-z_][\w.']*", goal)) if goal else "")
    wanted = tuple(s for s in sources if not (goal and s == "lemmas"))
    loaded = load_sources(root, wanted, lemma_index_path, warn=warn)
    result = {"query": query, "goal": goal, "root": str(root), "sources": {}}
    for s in sources:
        if goal and s == "lemmas":
            try:
                hits = goal_hits(root, goal, limit, lemma_index_path)
            except Exception as exc:
                warn(f"kb_search: skipping lemmas: {type(exc).__name__}: {exc}")
                hits = []
            searched = None
        else:
            docs = loaded.get(s, [])
            hits = Bm25(docs).search(text_query) if text_query else []
            searched = len(docs)
        result["sources"][s] = {"searched": searched, "matches": len(hits),
                                "hits": [hit_record(sc, d) for sc, d in hits[:limit]]}
    return result


def _clip(s: str, width: int) -> str:
    s = " ".join(str(s).split())
    return s if len(s) <= width else s[:width - 1] + "…"


def format_text(result: dict, width: int = 160) -> str:
    out = []
    label = result["query"] or ""
    if result.get("goal"):
        label = (label + " " if label else "") + f"(goal: {_clip(result['goal'], 60)})"
    out.append(f"kb_search: {label}")
    for s, sec in result["sources"].items():
        shown = len(sec["hits"])
        out.append("")
        out.append(f"== {s}: {SOURCE_TITLES[s]} — {shown} of {sec['matches']} matches")
        for n, h in enumerate(sec["hits"], start=1):
            tag = h["trust"]
            if s == "attempts":
                head = f"{h['id']}  [{tag}]"
                out.append(f"  {n}. {head}")
                out.append(f"     {_clip(h['title'], width)}")
                if h.get("status"):
                    out.append(f"     status: {_clip(h['status'], width - 8)}")
                if h.get("outcome"):
                    out.append(f"     outcome: {h['outcome']}")
                if h.get("summary"):
                    out.append(f"     {_clip(h['summary'], width)}")
                if h.get("kits"):
                    out.append(f"     kits: {_clip(', '.join(h['kits']), width - 6)}")
            elif s == "lemmas":
                tags = [tag] + (["demo"] if h.get("demo") else []) + list(h.get("tags", []))
                out.append(f"  {n}. {h['id']}  [{'; '.join(tags)}]")
                out.append(f"     import {h.get('module', '')}")
                out.append(f"     {_clip(h['summary'], width)}")
                if h.get("shared"):
                    out.append(f"     shared: {_clip(', '.join(h['shared']), width - 8)}")
            elif s == "catalog":
                out.append(f"  {n}. {h['id']}  [{tag}; {h.get('kind', '')}; {h.get('stage', '')}]")
                if h.get("heading"):
                    out.append(f"     {_clip(h['heading'], width)}")
                out.append(f"     {_clip(h['summary'], width)}")
                if h.get("kind") == "lean":
                    out.append(f"     card: python scripts/kit_card.py {h['id']}")
            elif s == "literature":
                audit = f"; {h['audit']}" if h.get("audit") else ""
                out.append(f"  {n}. {h['id']}  [{tag}{audit}]")
                out.append(f"     {_clip(h['title'], width)}")
                if h.get("summary"):
                    out.append(f"     {_clip(h['summary'], width)}")
            else:  # barriers
                status = f"; {h['status']}" if h.get("status") else ""
                out.append(f"  {n}. {h['id']}  [{tag}{status}; {h.get('source', '')}]")
                out.append(f"     {_clip(h['title'], width)}")
                if h.get("summary"):
                    out.append(f"     {_clip(h['summary'], width)}")
            out.append(f"     {h['path']}")
    return "\n".join(out)


def stats(root: Path, lemma_index_path: Path | None = None, warn=print) -> dict:
    loaded = load_sources(root, SOURCES, lemma_index_path, warn=warn)
    out: dict = {s: {"items": len(docs), "trust": dict(Counter(d.trust for d in docs))} for s, docs in loaded.items()}
    att = loaded.get("attempts", [])
    out["attempts"]["with_metadata"] = sum(1 for d in att if d.extra.get("metadata"))
    out["attempts"]["outcomes"] = dict(Counter(d.extra.get("outcome") or "unset" for d in att))
    return out


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        try:
            stream.reconfigure(encoding="utf-8")
        except (AttributeError, ValueError):
            pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("query", nargs="*", help="search words (English or Chinese); ids match exactly")
    ap.add_argument("--goal", help="a Lean statement: rank Lean theorems by statement shape (lemma_index related)")
    ap.add_argument("--source", action="append", choices=SOURCES,
                    help="search only this source (repeatable); default: all")
    ap.add_argument("--limit", type=int, default=5, help="hits shown per source (default 5)")
    ap.add_argument("--json", action="store_true", help="print JSON instead of text")
    ap.add_argument("--width", type=int, default=160, help="line width of the text output")
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="toolkit checkout (default: this one)")
    ap.add_argument("--lemma-index", type=Path, help="prebuilt lemma_index.py JSON (default: build it, ~3 s)")
    ap.add_argument("--stats", action="store_true", help="count the items in each source and exit")
    ap.add_argument("--check-attempts", action="store_true",
                    help="check the optional metadata blocks of attempt write-ups and exit")
    args = ap.parse_args(argv)
    root = args.root.resolve()
    warn = lambda msg: print(msg, file=sys.stderr)  # noqa: E731

    if args.check_attempts:
        problems = check_attempts(root)
        for p in problems:
            print(p)
        print(f"{'FAIL' if problems else 'PASS'}: attempt metadata blocks"
              f"{f' ({len(problems)} problems)' if problems else ''}")
        return 1 if problems else 0
    if args.stats:
        print(json.dumps(stats(root, args.lemma_index, warn), ensure_ascii=False, indent=2))
        return 0
    query = " ".join(args.query).strip()
    if not query and not args.goal:
        ap.error("give search words, --goal, --stats or --check-attempts")
    if args.limit < 1:
        ap.error("--limit must be at least 1")
    sources = tuple(dict.fromkeys(args.source)) if args.source else SOURCES
    result = run_search(root, query, sources, args.limit, args.goal, args.lemma_index, warn)
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        print(format_text(result, args.width))
    return 0 if any(sec["hits"] for sec in result["sources"].values()) else 1


if __name__ == "__main__":
    sys.exit(main())

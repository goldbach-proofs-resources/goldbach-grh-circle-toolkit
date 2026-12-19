#!/usr/bin/env python3
"""Print what an agent needs to apply one kit, built from the Lean source on demand.

The tool catalog says what a kit is about and lists its main declarations
(`symbols`), but to use a kit an agent still had to open the Lean file and work
out each theorem's hypotheses, find a worked example, and find out which other
kits it needs. This tool prints all of that as one card:

  - the kit's heading, catalog summary, stage, trust tier, import line and file;
  - each main declaration: what it needs (hypotheses), what it gives
    (conclusion), its docstring and line;
  - the worked examples in `lean/Examples/` that import the kit, with their
    docstrings and the kit declarations each one uses;
  - the toolkit kits it imports, and the kits that import it;
  - the dependency-first export order for a single delivery file
    (`plan_fragments`);
  - the recorded attempts that name the kit.

The card is computed from the checkout every time, so it cannot go stale.
Nothing is stored in the catalog.

  python scripts/kit_card.py TaylorClassBoundKit
  python scripts/kit_card.py class_bound            # a declaration name finds its kit
  python scripts/kit_card.py TaylorClassBoundKit --all --json
  python scripts/kit_card.py --check-symbols        # catalog symbols that match no declaration

Standard library only; no network. Building the theorem index takes about
3 seconds; `--lemma-index FILE` reuses one built by `lemma_index.py build`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS.parent
if str(SCRIPTS) not in sys.path:
    sys.path.insert(0, str(SCRIPTS))

MODULE_DOC = re.compile(r"/-!(.*?)-/", re.S)
BINDER = re.compile(r"(?:∃!?|∀|λ|\bfun\b)\s")
EXAMPLES_PREFIX = "Examples"
TIER2_DIR = "lean/TwistedPrimeSumGRH/"
MAX_OTHER = 12  # other public theorems listed by name when --all is not given
MAX_UNUSED_EXAMPLES = 3  # examples shown when none visibly uses the kit


class CardError(LookupError):
    pass


# ---------------------------------------------------------------- loading

def load_index(root: Path, prebuilt: Path | None = None) -> dict:
    import lemma_index

    if prebuilt is not None:
        return lemma_index.load(prebuilt)
    return lemma_index.build(root, profile="toolkit")


def load_kits(root: Path) -> dict[str, dict]:
    import tool_catalog

    return {e["id"]: e for e in tool_catalog.load_merged_entries(root) if e.get("kind") == "lean"}


class Repo:
    """The catalog kits and the theorem index of one checkout, with lookups between them."""

    def __init__(self, root: Path, index: dict, kits: dict[str, dict]):
        self.root, self.index, self.kits = root, index, kits
        self.mods = index["modules"]
        self.mod_by_name = {m["name"]: i for i, m in enumerate(self.mods)}
        self.kit_by_import = {e.get("import"): k for k, e in kits.items() if e.get("import")}
        self.decls_by_mod: dict[int, list[dict]] = {}
        for d in index["decls"]:
            self.decls_by_mod.setdefault(d["module"], []).append(dict(d, kind=d.get("kind", "theorem")))
        for d in index["defs"]:
            self.decls_by_mod.setdefault(d["module"], []).append(dict(d, kind=d.get("kind", "def")))
        for ds in self.decls_by_mod.values():
            ds.sort(key=lambda d: d["line"])
        self.importers: dict[int, list[int]] = {}
        for i, m in enumerate(self.mods):
            for j in m.get("imports", []):
                self.importers.setdefault(j, []).append(i)
        self._src: dict[int, list[str]] = {}
        self._code: dict[int, list[str]] = {}

    def lines(self, mi: int) -> list[str]:
        if mi not in self._src:
            path = self.root / self.mods[mi]["path"]
            self._src[mi] = path.read_text(encoding="utf-8", errors="replace").splitlines()
        return self._src[mi]

    def resolve(self, query: str) -> tuple[str, str | None]:
        """(kit id, declaration full name or None) for a kit id, module name or declaration name."""
        folded = {k.casefold(): k for k in self.kits}
        if query.casefold() in folded:
            return folded[query.casefold()], None
        if query in self.kit_by_import:
            return self.kit_by_import[query], None
        hits = [(mi, d) for mi, ds in self.decls_by_mod.items() for d in ds
                if not d.get("private") and (d["name"] == query or d["name"].endswith("." + query))]
        kit_hits = [(self.kit_by_import.get(self.mods[mi]["name"]), d) for mi, d in hits]
        kit_hits = [(k, d) for k, d in kit_hits if k]
        if len(kit_hits) == 1:
            return kit_hits[0][0], kit_hits[0][1]["name"]
        if len(kit_hits) > 1:
            names = ", ".join(sorted(d["name"] for _, d in kit_hits)[:8])
            raise CardError(f"{query!r} names {len(kit_hits)} declarations in kits: {names}; give the full name")
        raise CardError(f"no kit, module or kit declaration named {query!r}")

    def find_symbol(self, kit_mi: int, symbol: str) -> tuple[int, dict] | None:
        """A catalog symbol, looked up in the kit's module, then in the examples that import it."""
        for mi in [kit_mi] + [i for i in self.importers.get(kit_mi, [])
                              if self.mods[i]["name"].startswith(EXAMPLES_PREFIX)]:
            for d in self.decls_by_mod.get(mi, []):
                if d["name"] == symbol or d["name"].endswith("." + symbol):
                    return mi, d
        return None


# ---------------------------------------------------------------- source helpers

def docstring_before(lines: list[str], line: int) -> str:
    """The `/-- … -/` doc comment attached to the declaration starting on 1-based `line`."""
    i = line - 2
    while i >= 0 and (not lines[i].strip() or lines[i].lstrip().startswith("@[")):
        i -= 1
    if i < 0 or not lines[i].rstrip().endswith("-/"):
        return ""
    text = "\n".join(lines[:i + 1])
    close = text.rindex("-/")
    start = text.rfind("/-", 0, close)
    if start < 0 or not text.startswith("/--", start):  # an ordinary or module comment
        return ""
    return " ".join(text[start + 3:close].split())


def module_heading(lines: list[str]) -> tuple[str, str]:
    """(heading, first paragraph) of the file's `/-! … -/` module doc."""
    m = MODULE_DOC.search("\n".join(lines))
    if not m:
        return "", ""
    body = [ln.strip() for ln in m.group(1).strip().splitlines()]
    heading = next((ln.lstrip("# ").strip() for ln in body if ln.startswith("#")), "")
    para, started = [], False
    for ln in body:
        if ln.startswith("#"):
            started = True
            continue
        if not ln:
            if para:
                break
            continue
        if started or not heading:
            para.append(ln)
    return heading, " ".join(para)


def split_statement(stmt: str) -> tuple[list[str], str]:
    """(hypotheses, conclusion) of a theorem statement."""
    import lemma_index

    try:
        start, premises = lemma_index.split_statement(stmt)
    except Exception:  # an unusual statement shape: show it whole
        return [], stmt.lstrip(": ").strip()
    concl = stmt[start:].strip()
    # `A ↔ ∃ w : ℕ → ℤ, …`: an arrow inside a binder's type is not a hypothesis arrow.
    for k, p in enumerate(premises):
        if _open_binder(p):
            at = stmt.find(p[:24])
            if at >= 0:
                premises, concl = premises[:k], stmt[at:]
                break
    if concl.startswith(":"):
        concl = concl[1:].strip()
    return [" ".join(p.split()) for p in premises], " ".join(concl.split())


def _open_binder(text: str) -> bool:
    """Whether `text` starts a ∃/∀/fun binder whose body is not inside `text`."""
    for m in BINDER.finditer(text):
        rest = text[m.end():]
        if not any(sep in rest for sep in (",", "=>", "↦")):
            return True
    return False


def code_lines(repo: Repo, mi: int) -> list[str]:
    """The module's lines with comments and docstrings blanked (line numbers kept)."""
    import lemma_index

    if mi not in repo._code:
        repo._code[mi] = lemma_index.blank_comments("\n".join(repo.lines(mi))).split("\n")
    return repo._code[mi]


def body_text(repo: Repo, mi: int, d: dict) -> str:
    """Code of one declaration, without comments: from its line to the next declaration's line."""
    lines = code_lines(repo, mi)
    later = [x["line"] for x in repo.decls_by_mod.get(mi, []) if x["line"] > d["line"]]
    end = min(later) - 1 if later else len(lines)
    return "\n".join(lines[d["line"] - 1:end])


def opened_namespaces(repo: Repo, mi: int) -> set[str]:
    """Namespaces opened anywhere in the module (`open A B`, `open scoped A`)."""
    out: set[str] = set()
    for ln in code_lines(repo, mi):
        s = ln.strip()
        if s.startswith("open "):
            out.update(w for w in s[5:].split() if w not in ("scoped", "in") and not w.startswith("("))
    return out


def uses_of(text: str, kit_names: list[str], example_name: str, opened: set[str]) -> list[str]:
    """Short names of the kit declarations that `text` refers to.

    A qualified reference (`Ns.name`, any prefix of the namespace) always counts. A bare
    `name` counts only where it can resolve: the file opens the declaration's namespace,
    or the example is declared inside it."""
    used = set()
    for full in kit_names:
        if full == example_name:
            continue
        ns, _, name = full.rpartition(".")
        last = ns.rpartition(".")[2]
        qualified = r"(?<![\w'])(?:[\w.']*\.)?" + re.escape(last) + r"\." + re.escape(name) + r"(?![\w'])"
        if ns and re.search(qualified, text):
            used.add(name)
            continue
        bare_ok = not ns or example_name.startswith(ns + ".") or any(
            ns == o or ns.endswith("." + o) for o in opened)
        if bare_ok and re.search(r"(?<![\w.'])" + re.escape(name) + r"(?![\w'])", text):
            used.add(name)
    return sorted(used)


def short(name: str) -> str:
    return name.split(".")[-1]


# ---------------------------------------------------------------- the card

def decl_record(repo: Repo, mi: int, d: dict) -> dict:
    rec = {"name": d["name"], "kind": d.get("kind", "theorem"), "line": d["line"],
           "path": f"{repo.mods[mi]['path']}:{d['line']}",
           "docstring": docstring_before(repo.lines(mi), d["line"])}
    if "statement" in d:
        hyps, concl = split_statement(d["statement"])
        rec.update({"statement": " ".join(d["statement"].split()), "needs": hyps, "gives": concl})
    else:
        rec["signature"] = " ".join(d.get("signature", "").split())
    return rec


def build_card(repo: Repo, kit_id: str, focus: str | None = None, show_all: bool = False) -> dict:
    entry = repo.kits[kit_id]
    mod_name = entry.get("import", "")
    if mod_name not in repo.mod_by_name:
        raise CardError(f"{kit_id}: module {mod_name!r} is not in the theorem index")
    mi = repo.mod_by_name[mod_name]
    path = repo.mods[mi]["path"]
    heading, intro = module_heading(repo.lines(mi))
    public = [d for d in repo.decls_by_mod.get(mi, []) if not d.get("private")]

    main, missing, seen = [], [], set()
    for sym in entry.get("symbols", []):
        hit = repo.find_symbol(mi, sym)
        if hit is None:
            missing.append(sym)
            continue
        smi, d = hit
        if d["name"] not in seen:
            seen.add(d["name"])
            main.append(decl_record(repo, smi, d))
    if not entry.get("symbols"):  # no catalog list: the public theorems, main results last in the file
        for d in [x for x in public if x.get("kind") in ("theorem", "refutation")][-8:]:
            seen.add(d["name"])
            main.append(decl_record(repo, mi, d))
    if focus and focus not in seen:
        d = next(x for x in public if x["name"] == focus)
        seen.add(focus)
        main.insert(0, decl_record(repo, mi, d))
    others = [d for d in public if d["name"] not in seen]
    other_recs = [decl_record(repo, mi, d) for d in others] if show_all else \
        [{"name": d["name"], "kind": d.get("kind", "theorem"), "line": d["line"]} for d in others]

    kit_names = sorted(seen | {d["name"] for d in public})
    examples = []
    for ei in sorted(repo.importers.get(mi, [])):
        if not repo.mods[ei]["name"].startswith(EXAMPLES_PREFIX):
            continue
        for d in repo.decls_by_mod.get(ei, []):
            if d.get("private") or d.get("kind") not in ("theorem", "refutation"):
                continue
            used = uses_of(body_text(repo, ei, d), kit_names, d["name"], opened_namespaces(repo, ei))
            examples.append({"name": d["name"], "module": repo.mods[ei]["name"],
                             "path": f"{repo.mods[ei]['path']}:{d['line']}",
                             "docstring": docstring_before(repo.lines(ei), d["line"]),
                             "statement": " ".join(d["statement"].split()), "uses": used})

    imports = [repo.mods[j]["name"] for j in repo.mods[mi].get("imports", [])]
    used_by = sorted(repo.mods[i]["name"] for i in repo.importers.get(mi, [])
                     if not repo.mods[i]["name"].startswith(EXAMPLES_PREFIX))
    try:
        import plan_fragments

        order = plan_fragments.plan_fragments(plan_fragments.load_catalog(repo.root / "docs" / "tool_catalog.json"),
                                              kit_id)
        order_note = ""
    except Exception as exc:  # Tier 2 kits and kits with non-local imports have no fragment plan
        order, order_note = [], str(exc)
    try:
        import kb_search

        attempts = [{"id": a.id, "title": a.title, "status": a.extra.get("status", ""), "path": a.path}
                    for a in kb_search.load_attempts(repo.root, {kit_id}) if kit_id in a.extra.get("kits", [])]
    except Exception:
        attempts = []

    attribution = f"docs/attribution.d/{kit_id}.md"
    return {
        "id": kit_id, "import": mod_name, "path": path, "stage": entry.get("stage", ""),
        "tier": 2 if path.startswith(TIER2_DIR) else 1,
        "heading": heading, "intro": intro, "summary": entry.get("summary", ""),
        "main": main, "missing_symbols": missing, "others": other_recs,
        "examples": examples, "imports_toolkit": [n for n in imports if not n.startswith(EXAMPLES_PREFIX)],
        "used_by": used_by, "fragment_order": order, "fragment_note": order_note,
        "attempts": attempts,
        "attribution": attribution if (repo.root / attribution).is_file() else "",
    }


def check_symbols(repo: Repo) -> list[str]:
    """Catalog `symbols` that match no declaration in the kit or in an example importing it."""
    problems = []
    for kit_id, entry in sorted(repo.kits.items()):
        mi = repo.mod_by_name.get(entry.get("import", ""))
        if mi is None:
            problems.append(f"{kit_id}: module {entry.get('import')!r} is not in the theorem index")
            continue
        for sym in entry.get("symbols", []):
            if repo.find_symbol(mi, sym) is None:
                problems.append(f"{kit_id}: symbol {sym!r} matches no declaration")
    return problems


# ---------------------------------------------------------------- output

def _clip(s: str, width: int) -> str:
    s = " ".join(str(s).split())
    return s if len(s) <= width else s[:width - 1] + "…"


def format_card(card: dict, width: int = 160) -> str:
    out = []
    trust = "lean, Tier 2 (checked against the upstream GRH closure)" if card["tier"] == 2 else "lean, Tier 1"
    out.append(f"# {card['id']}  [{trust}; stage {card['stage']}]")
    if card["heading"]:
        out.append(card["heading"])
    if card["intro"]:
        out.append(_clip(card["intro"], width * 2))
    if card["summary"] and card["summary"] != card["intro"]:
        out.append(f"catalog: {_clip(card['summary'], width * 2)}")
    out.append(f"import {card['import']}")
    out.append(f"file   {card['path']}")

    def decl(rec: dict) -> None:
        out.append("")
        out.append(f"## {short(rec['name'])}  ({rec['kind']}, {rec['path']})")
        out.append(f"   {rec['name']}")
        if rec.get("docstring"):
            out.append(f"   {_clip(rec['docstring'], width * 2)}")
        if "gives" in rec:
            if rec["needs"]:
                out.append("   needs:")
                out.extend(f"     - {_clip(h, width)}" for h in rec["needs"])
            out.append(f"   gives: {_clip(rec['gives'], width * 2)}")
        else:
            out.append(f"   signature: {_clip(rec.get('signature', ''), width * 2)}")

    out.append("")
    out.append(f"== Main declarations ({len(card['main'])})")
    for rec in card["main"]:
        decl(rec)
    if card["missing_symbols"]:
        out.append("")
        out.append(f"   catalog symbols with no matching declaration: {', '.join(card['missing_symbols'])}")
    if card["others"]:
        out.append("")
        out.append(f"== Other public declarations ({len(card['others'])})")
        if "docstring" in card["others"][0]:
            for rec in card["others"]:
                decl(rec)
        else:
            names = [f"{short(r['name'])} ({r['kind']}, line {r['line']})" for r in card["others"][:MAX_OTHER]]
            more = len(card["others"]) - MAX_OTHER
            out.append("   " + ", ".join(names) + (f", and {more} more (--all)" if more > 0 else ""))
    out.append("")
    using = [ex for ex in card["examples"] if ex["uses"]]
    rest = [ex for ex in card["examples"] if not ex["uses"]]
    shown = using if using else rest[:MAX_UNUSED_EXAMPLES]
    out.append(f"== Worked examples ({len(using)} use this kit's declarations"
               + (f"; {len(rest)} more in files that import it" if rest else "") + ")")
    for ex in shown:
        out.append(f"   {short(ex['name'])}  ({ex['path']})")
        if ex["docstring"]:
            out.append(f"     {_clip(ex['docstring'], width)}")
        out.append(f"     {_clip(ex['statement'], width)}")
        if ex["uses"]:
            out.append(f"     uses: {', '.join(ex['uses'])}")
    if not card["examples"]:
        out.append("   none in lean/Examples/")
    out.append("")
    out.append("== Builds on / used by")
    out.append(f"   imports from the toolkit: {', '.join(card['imports_toolkit']) or 'none (Mathlib only)'}")
    used = card["used_by"]
    out.append(f"   imported by {len(used)} module(s)" + (f": {', '.join(used[:10])}" if used else "")
               + (", …" if len(used) > 10 else ""))
    out.append("")
    out.append("== Delivery: fragment export order")
    if card["fragment_order"]:
        out.append(f"   {json.dumps(card['fragment_order'])}  (see docs/tooling/AGENT_TOOL_WORKFLOWS.md)")
    else:
        out.append(f"   no single-file plan: {_clip(card['fragment_note'], width)}")
    if card["attempts"]:
        out.append("")
        out.append(f"== Recorded attempts that name it ({len(card['attempts'])})")
        for a in card["attempts"]:
            out.append(f"   {a['id']}: {_clip(a['status'] or a['title'], width - 20)}")
            out.append(f"     {a['path']}")
    if card["attribution"]:
        out.append("")
        out.append(f"attribution: {card['attribution']}")
    return "\n".join(out)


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
    ap.add_argument("kit", nargs="?", help="catalog id, module name, or a declaration name in a kit")
    ap.add_argument("--all", action="store_true", help="show every public declaration in full")
    ap.add_argument("--json", action="store_true", help="print JSON instead of text")
    ap.add_argument("--width", type=int, default=160, help="line width of the text output")
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="toolkit checkout (default: this one)")
    ap.add_argument("--lemma-index", type=Path, help="prebuilt lemma_index.py index (default: build it, ~3 s)")
    ap.add_argument("--check-symbols", action="store_true",
                    help="list catalog symbols that match no declaration; exit 1 if any")
    args = ap.parse_args(argv)
    if not args.kit and not args.check_symbols:
        ap.error("give a kit (or a declaration name), or --check-symbols")
    root = args.root.resolve()
    repo = Repo(root, load_index(root, args.lemma_index), load_kits(root))
    if args.check_symbols:
        problems = check_symbols(repo)
        for p in problems:
            print(p)
        print(f"{'FAIL' if problems else 'PASS'}: catalog symbols of {len(repo.kits)} kits"
              f"{f' ({len(problems)} unmatched)' if problems else ''}")
        return 1 if problems else 0
    try:
        kit_id, focus = repo.resolve(args.kit)
        card = build_card(repo, kit_id, focus, args.all)
    except CardError as exc:
        print(f"kit_card: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(card, ensure_ascii=False, indent=2) if args.json else format_card(card, args.width))
    return 0


if __name__ == "__main__":
    sys.exit(main())

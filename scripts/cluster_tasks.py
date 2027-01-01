#!/usr/bin/env python3
"""Group tasks by approximate statement shape for manual review.

Use --snapshot FILE to read an offline JSON array of task records with id and
statement fields. Otherwise fetch a bounded read-only snapshot of public tasks.
The comparison is textual and never establishes logical implication.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import sys
import time
import urllib.error
import urllib.request
import urllib.parse
from collections import defaultdict

BASE = "https://www.goldbach.tech"
PAGE_LIMIT = 100  # the desk rejects anything above this
RATE_LIMIT_SLEEP = (2.0, 8.0, 20.0)  # backoff for HTTP 429, which the desk does return

# integer / rational literals, optionally wrapped as ((n : ℝ) / m) or (m : ℝ)
RE_NUM = re.compile(r"\b\d+(?:\s*/\s*\d+)?\b")
RE_WS = re.compile(r"\s+")
RE_VAR = re.compile(r"\bx(\d+)\b")  # Lean binders in these statements are x1, x2, ...


def _canonical_vars(text: str) -> str:
    """Rename ``x12``/``x3``/... to ``v0``/``v1``/... in order of first appearance.

    Two cuts that state the same thing with a different number of auxiliary ``have``
    bindings differ only in the numbering. Without this, a family whose members gained
    or lost one binder never clusters, even though a human reads them as one claim.
    Order of first appearance is used so the renaming is stable under the statement
    being otherwise unchanged.
    """
    seen: dict[str, str] = {}

    def rename(match: re.Match[str]) -> str:
        name = match.group(0)
        if name not in seen:
            seen[name] = "v%d" % len(seen)
        return seen[name]

    return RE_VAR.sub(rename, text)


def _split_arrows(text: str) -> list[str]:
    """Split on top-level ``→`` or ``->`` only, so a nested implication is not a boundary."""
    parts, depth, cur = [], 0, []
    # Keep the ASCII biconditional <-> intact.
    for ch in re.sub(r"(?<!<)->", "→", text):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        if depth == 0 and ch == "→":
            parts.append("".join(cur))
            cur = []
            continue
        cur.append(ch)
    parts.append("".join(cur))
    return [p.strip() for p in parts if p.strip()]


def mask_statement(text: str) -> str:
    """Keep guards and structurally sensitive literals. This is a heuristic."""
    if not text or not text.strip():
        return ""
    segments = _split_arrows(text)
    if not segments:
        return ""
    head = "→".join(segments[:-1])
    tail = segments[-1]
    # _split_arrows normalizes -> to →. An arrow left in the tail
    # can still guard a conclusion inside parentheses, so keep its literals.
    # Only mask a simple conclusion, after any leading binders.
    prefix, comma, conclusion = tail.rpartition(",")
    if not any(mark in tail for mark in ("→", "^", "%", "≡", "∣", "∃", "∈", "mod", "MOD")):
        tail = prefix + comma + RE_NUM.sub("#", conclusion)
    return RE_WS.sub("", _canonical_vars(head + "⊢" + tail))


def cluster(records: list[dict]) -> list[dict]:
    """Group ``{"id","points","statement"}`` records by :func:`mask_statement`.

    Returns clusters with at least two members, sorted by total points descending.
    Each cluster is ``{"shape", "ids", "points"}``; records without a statement are
    skipped (the desk hides the statement of an unclaimed cut until it is claimed, so
    such records simply cannot be clustered).
    """
    groups: dict[str, list[dict]] = defaultdict(list)
    for rec in records:
        shape = mask_statement(rec.get("statement") or "")
        if shape:
            groups[shape].append(rec)
    out = []
    for shape, members in groups.items():
        if len(members) < 2:
            continue
        out.append({
            "shape": shape,
            "ids": [m["id"] for m in members],
            "points": sum(int(m.get("points") or 0) for m in members),
        })
    out.sort(key=lambda c: (-c["points"], -len(c["ids"])))
    return out


def fetch_page(offset: int, retries: int = 3) -> list[dict]:
    """Return the raw page so filtering cannot truncate pagination."""
    url = "%s/api/tasks?limit=%d&offset=%d" % (BASE, PAGE_LIMIT, offset)
    last: Exception | None = None
    for attempt in range(retries):
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                payload = json.load(response)
            tasks = payload.get("tasks") or []
            return tasks
        except (urllib.error.URLError, TimeoutError, ValueError) as exc:
            last = exc
            time.sleep(1.5 ** attempt)
    print("warning: page offset=%d failed (%s)" % (offset, type(last).__name__), file=sys.stderr)
    return []


class RateLimited(RuntimeError):
    """The desk answered HTTP 429 for this task even after backing off.

    This is deliberately *not* folded into an empty statement: "the desk refused to
    answer" and "this task has no published statement" are different facts, and a tool
    that prints the first as the second is worse than no tool.
    """


def fetch_statement(task_id: str) -> str:
    """The frozen Lean statement; ``""`` when the desk serves none.

    Unclaimed cuts hide their frozen statement, so an empty return is normal. A 429 is
    **not** normal and raises :class:`RateLimited` after the backoff ladder is spent.
    """
    url = "%s/api/task?lemma=%s" % (BASE, urllib.parse.quote(task_id, safe=""))
    last: Exception | None = None
    for delay in RATE_LIMIT_SLEEP:
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                return str((json.load(response) or {}).get("statement") or "")
        except urllib.error.HTTPError as exc:
            if exc.code == 429:
                last = exc
                time.sleep(delay)
                continue
            time.sleep(1.0)
            last = exc
        except (urllib.error.URLError, TimeoutError, ValueError) as exc:
            time.sleep(1.0)
            last = exc
    if isinstance(last, urllib.error.HTTPError) and last.code == 429:
        raise RateLimited(task_id) from last
    return ""


def collect(max_pages: int, free_only: bool, max_tasks: int, workers: int) -> tuple[list[dict], int, int]:
    """Walk the task list, then fetch frozen statements for at most ``max_tasks`` tasks.

    Return records, absent statements, and rate-limited requests separately.
    """
    records: list[dict] = []
    for page in range(max_pages):
        tasks = fetch_page(page * PAGE_LIMIT)
        if not tasks:
            break
        for task in tasks:
            if free_only and task.get("active_claims"):
                continue
            records.append({
                "id": str(task.get("id")),
                "points": int(task.get("points") or 0),
                "statement": "",
            })
        if len(tasks) < PAGE_LIMIT or len(records) >= max_tasks:
            break
    records = records[:max_tasks]
    if not records:
        return [], 0, 0
    limited = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, workers)) as pool:
        futures = {pool.submit(fetch_statement, r["id"]): r for r in records}
        for future in concurrent.futures.as_completed(futures):
            record = futures[future]
            try:
                record["statement"] = future.result()
            except RateLimited:
                limited += 1
                record["statement"] = ""
    hidden = sum(1 for r in records if not r["statement"].strip()) - limited
    return records, hidden, limited


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--max-pages", type=int, default=20, metavar="N",
                        help="stop after N pages of %d tasks (default 20)" % PAGE_LIMIT)
    parser.add_argument("--free-only", action="store_true",
                        help="only consider tasks with no active claim")
    parser.add_argument("--max-tasks", type=int, default=300, metavar="N",
                        help="fetch frozen statements for at most N tasks (default 300); "
                             "each one is a separate API call")
    parser.add_argument("--workers", type=int, default=1, metavar="K",
                        help="parallel statement fetches (default 1); the desk answers "
                             "HTTP 429 to large bursts")
    parser.add_argument("--json", action="store_true", help="print clusters as JSON")
    parser.add_argument("--snapshot", help="offline JSON array of tasks")
    args = parser.parse_args(argv)

    if min(args.max_pages, args.max_tasks, args.workers) < 1:
        print("error: page, task and worker limits must be positive", file=sys.stderr)
        return 2

    if args.snapshot:
        try:
            with open(args.snapshot, encoding="utf-8-sig") as source:
                data = json.load(source)
            if not isinstance(data, list) or any(
                not isinstance(t, dict) or not t.get("id")
                or not isinstance(t.get("statement") or "", str) for t in data
            ):
                raise ValueError("expected an array of tasks with id and optional statement")
            records = [t for t in data if not args.free_only or not t.get("active_claims")][:args.max_tasks]
            for task in records:
                task["points"] = int(task.get("points") or 0)
        except (OSError, ValueError, TypeError) as exc:
            print(f"snapshot error: {exc}", file=sys.stderr)
            return 2
        hidden = sum(not (r.get("statement") or "").strip() for r in records)
        limited = 0
    else:
        records, hidden, limited = collect(args.max_pages, args.free_only, args.max_tasks, args.workers)
    clusters = cluster(records)
    with_statement = sum(1 for r in records if (r.get("statement") or "").strip())

    if args.json:
        json.dump({"tasks": len(records), "with_statement": with_statement,
                   "no_statement": hidden, "rate_limited": limited,
                   "clusters": clusters}, sys.stdout, ensure_ascii=False, indent=2)
        sys.stdout.write("\n")
        return 0

    print("tasks=%d  with_statement=%d  no_statement=%d  rate_limited=%d  clusters=%d"
          % (len(records), with_statement, hidden, limited, len(clusters)))
    if hidden:
        print("note: the desk does not serve the frozen statement of every task "
              "(unclaimed cuts hide it); %d of %d had none" % (hidden, len(records)))
    if limited:
        print("warning: %d task(s) were rate-limited (HTTP 429) even after backing off, "
              "so the clusters below are incomplete -- re-run with fewer --workers"
              % limited, file=sys.stderr)
    if not clusters:
        print("no two tasks share a statement shape in that window")
        return 0
    print("")
    print("%5s %7s  %s" % ("size", "points", "representative id"))
    for item in clusters:
        print("%5d %7d  %s" % (len(item["ids"]), item["points"], item["ids"][0]))
    print("")
    print("Check the original statements before reusing any proof.")
    return 0


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    sys.exit(main())

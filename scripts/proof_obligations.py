#!/usr/bin/env python3
"""Plan a root proof from named Lean propositions. Planning never certifies a proof."""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path


def unique(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate key {key!r}")
        obj[key] = value
    return obj


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ident(name):
    require(isinstance(name, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_']*", name),
            f"expected a simple Lean identifier, got {name!r}")


def plan(spec, target=None):
    """Compute the least fixed point of Horn rules, retaining acyclic witnesses."""
    require(isinstance(spec, dict) and set(spec) ==
            {"module", "namespace", "root", "nodes", "rules", "equivalences"},
            "expected module, namespace, root, nodes, rules, equivalences")
    for key in ("module", "namespace"):
        require(isinstance(spec[key], str), f"invalid {key}")
        for part in spec[key].split("."):
            ident(part)
    nodes = spec["nodes"]
    require(isinstance(nodes, dict) and nodes, "expected a nonempty node map")

    def node(key):
        ident(key)
        require(key in nodes, f"unknown obligation {key}")

    node(spec["root"])
    root = spec["root"] if target is None else target
    node(root)
    known = {}
    for key, data in nodes.items():
        ident(key)
        require(isinstance(data, dict) and set(data) <= {"summary", "proof", "evidence"}
                and isinstance(data.get("summary"), str) and data["summary"].strip(),
                f"invalid node {key}")
        if "proof" in data:
            ident(data["proof"])
            require("evidence" not in data, f"{key}: do not label evidence as a proof")
            known[key] = (data["proof"], [])
        elif "evidence" in data:
            require(data["evidence"] in ("conditional", "numerical", "excluded"),
                    f"unknown evidence for {key}")

    rules = []
    for field in ("rules", "equivalences"):
        require(isinstance(spec[field], list), f"{field} must be a list")
        for edge in spec[field]:
            require(isinstance(edge, dict) and "theorem" in edge, f"bad {field} entry")
            thm = edge["theorem"]
            ident(thm)
            if field == "rules":
                require(set(edge) == {"needs", "goal", "theorem"}
                        and isinstance(edge["needs"], list) and edge["needs"],
                        "a rule needs premises, a goal and a theorem")
                node(edge["goal"])
                for key in edge["needs"]:
                    node(key)
                rules.append((edge["goal"], thm, edge["needs"]))
            else:
                require(set(edge) == {"left", "right", "theorem"}, "invalid equivalence")
                a, b = edge["left"], edge["right"]
                node(a)
                node(b)
                rules.extend([(b, thm + ".mp", [a]), (a, thm + ".mpr", [b])])

    # Neither an implication cycle nor an iff provides a starting proof.
    while True:
        before = len(known)
        for goal, thm, deps in rules:
            if goal not in known and all(d in known for d in deps):
                known[goal] = (thm, deps)
        if len(known) == before:
            break

    # Prune unused alternatives once a node has a concrete derivation.
    edges = {}
    for key in nodes:
        edges[key] = [known[key]] if key in known else [
            (thm, deps) for goal, thm, deps in rules if goal == key]
    seen = set()
    pending = [root]
    while pending:
        key = pending.pop()
        if key not in seen:
            seen.add(key)
            pending.extend(d for _, deps in edges[key] for d in deps)
    return {
        "root": root,
        "plan_complete": root in known,
        "open_inputs": sorted(k for k in seen if not edges[k]),
        "unresolved": sorted(seen - known.keys()),
        "order": [k for k in known if k in seen],
        "nodes": {k: nodes[k] for k in nodes if k in seen},
        "steps": [{"goal": k, "theorem": thm, "needs": deps}
                  for k in nodes if k in seen for thm, deps in edges[k]],
        "equivalences": [e for e in spec["equivalences"]
                         if {e["left"], e["right"]} <= seen],
    }


def lean(spec, report):
    """Emit typed contracts and an assembly only when all inputs are supplied."""
    ns = "_root_." + spec["namespace"] + "."
    out = ["import " + spec["module"], "", "namespace RootObligationCheck"]
    selected = {}
    for i, step in enumerate(report["steps"]):
        key = step["goal"]
        deps = step["needs"]
        signature = " → ".join(ns + n for n in deps + [key])
        out.append(f"theorem edge{i} : {signature} := {ns}{step['theorem']}")
        out.append(f"#print axioms edge{i}")
        selected[key] = (i, deps)
    if report["plan_complete"]:
        out.append(f"theorem assembled : {ns}{report['root']} := by")
        for key in report["order"]:
            i, deps = selected[key]
            args = "".join(f" h{selected[d][0]}" for d in deps)
            out.append(f"  have h{i} : {ns}{key} := edge{i}{args}")
        out.extend([f"  exact h{selected[report['root']][0]}", "#print axioms assembled"])
    else:
        out.append("-- OPEN: no root theorem was generated.")
    return "\n".join(out + ["end RootObligationCheck"])


def describe(report):
    status = "PLAN COMPLETE (requires Lean verification)" if report["plan_complete"] else "OPEN"
    lines = [f"{report['root']} | {status}"]
    for step in report["steps"]:
        source = " + ".join(step["needs"]) or "named proof"
        lines.append(f"  {step['goal']} <- {source}  [{step['theorem']}]")
    for key in report["open_inputs"]:
        data = report["nodes"][key]
        lines.append(f"  INPUT {key} ({data.get('evidence', 'missing')}): {data['summary']}")
    if report["unresolved"]:
        lines.append("Unresolved (cycles cannot seed a proof): " + ", ".join(report["unresolved"]))
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument("--root", help="select another named proposition in this graph")
    parser.add_argument("--format", choices=["text", "json", "lean"], default="text")
    parser.add_argument("--require-complete", action="store_true",
                        help="exit 1 on an open plan, even if all available edges typecheck")
    args = parser.parse_args(argv)
    try:
        spec = json.loads(args.graph.read_text(encoding="utf-8"), object_pairs_hook=unique)
        report = plan(spec, args.root)
    except (ValueError, OSError, RecursionError) as exc:
        parser.error(str(exc))
    if args.format == "json":
        print(json.dumps(report, ensure_ascii=False, indent=2))
    elif args.format == "lean":
        print(lean(spec, report))
    else:
        print(describe(report))
    return int(args.require_complete and not report["plan_complete"])


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", newline="\n")
    raise SystemExit(main())

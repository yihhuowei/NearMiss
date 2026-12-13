"""Check that every label in data/benchmark.json is backed by a Lean proof of the right type.

For each certificate the script asks Lean to accept it at the type the label promises
(`S ↔ orig`, `S → orig`, `orig → S`, `S` or `¬ S`), then audits its axioms. It fails if a
certificate is missing, has the wrong type, or depends on `sorryAx` or `Lean.ofReduceBool`.

Usage:  python3 scripts/check_labels.py
"""

from __future__ import annotations

import re
import sys

from common import BUILD, LeanFile, iter_statements, load_benchmark, reference_of

TYPES = {
    "iff": "{s} ↔ {o}",
    "imp": "{s} → {o}",
    "weaker": "{o} → {s}",
    "holds": "{s}",
    "not": "¬ {s}",
}

# Which certificate each kind needs; other certificates are allowed as extras.
REQUIRED = {
    "faithful": None,
    "equivalent": "iff",
    "stronger": "imp",
    "weaker": "weaker",
    "trivial": "holds",
    "false": "not",
    "different": None,
}

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    bench = load_benchmark()
    problems_found = []
    lean = LeanFile("import NearMiss")
    n_certs = 0
    for problem, stmt in iter_statements(bench):
        ref = reference_of(problem)["lean"]
        kinds = {c["type"] for c in stmt["certificates"]}
        need = REQUIRED[stmt["kind"]]
        if need and need not in kinds:
            problems_found.append(f"{stmt['id']}: kind '{stmt['kind']}' needs a '{need}' certificate")
        for cert in stmt["certificates"]:
            ty = TYPES[cert["type"]].format(s=stmt["lean"], o=ref)
            lean.add((stmt["id"], cert["name"], "type"), f"example : {ty} := {cert['name']}")
            lean.add((stmt["id"], cert["name"], "axioms"), f"#print axioms {cert['name']}")
            n_certs += 1

    blocks = lean.run(BUILD / "LabelCheck.lean")
    for key, block in blocks.items():
        sid, name, what = key
        if block.errors:
            problems_found.append(f"{sid}: {name} ({what}): {block.errors[0]['data']}")
            continue
        if what == "axioms":
            info = " ".join(m["data"] for m in block.messages)
            axioms = set(re.findall(r"[\w.]+", info.split("axioms:", 1)[-1])) if "axioms:" in info else set()
            extra = axioms - STANDARD_AXIOMS
            if extra:
                problems_found.append(f"{sid}: {name} uses non-standard axioms {sorted(extra)}")

    n_stmts = sum(1 for _ in iter_statements(bench))
    uncertified = [s["id"] for _, s in iter_statements(bench) if not s["certificates"] and s["kind"] != "faithful"]
    print(f"{n_stmts} statements, {n_certs} certificates checked.")
    print(f"Labels without a Lean certificate: {', '.join(uncertified) or 'none'}")
    if problems_found:
        print("\nFAILED:")
        for p in problems_found:
            print("  -", p)
        return 1
    print("All certificates have the promised type and use only standard axioms.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

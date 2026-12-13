"""Run cheap, problem-agnostic Lean checks on every statement and tabulate what they catch.

Checks, all with a fixed heartbeat budget:

* prove      `cheap_close` proves the statement. For an open problem, this is a red flag.
* refute     `cheap_refute` proves its negation.
* plausible  random testing (`plausible`) finds a counterexample.
* imp / weak with the reference statement available, `cheap_close` proves
             `S → orig` / `orig → S`, i.e. recovers the relation automatically.

Writes results/flags.json and results/flags.md.

Usage:  lake build && python3 scripts/flags.py
"""

from __future__ import annotations

import json
from collections import defaultdict

from common import BUILD, RESULTS, LeanFile, iter_statements, load_benchmark, reference_of

HEARTBEATS = 200000
KIND_ORDER = ["faithful", "equivalent", "stronger", "weaker", "trivial", "false", "different"]


def unfold(*names: str) -> str:
    return "unfold " + " ".join(names)


def classify_plausible(block) -> str:
    text = " ".join(m["data"] for m in block.messages)
    if "Found a counter-example" in text:
        return "counterexample"
    if "failed to synthesize" in text or "Failed to create a `testable` instance" in text:
        return "not_testable"
    if "Unable to find a counter-example" in text or "gave up" in text:
        return "no_counterexample"
    return "error" if block.errors else "no_counterexample"


def main() -> None:
    bench = load_benchmark()
    lean = LeanFile(f"import NearMiss\nset_option maxHeartbeats {HEARTBEATS}")
    for problem, stmt in iter_statements(bench):
        s, o = stmt["lean"], reference_of(problem)["lean"]
        sid = stmt["id"]
        lean.add((sid, "prove"), f"example : {s} := by\n  {unfold(s)}\n  cheap_close")
        lean.add((sid, "refute"), f"example : ¬ {s} := by\n  {unfold(s)}\n  cheap_refute")
        lean.add((sid, "plausible"), f"example : {s} := by\n  {unfold(s)}\n  plausible")
        if stmt["kind"] != "faithful":
            lean.add((sid, "imp"), f"example : {s} → {o} := by\n  {unfold(s, o)}\n  cheap_close")
            lean.add((sid, "weak"), f"example : {o} → {s} := by\n  {unfold(s, o)}\n  cheap_close")

    blocks = lean.run(BUILD / "Flags.lean")

    rows = []
    for problem, stmt in iter_statements(bench):
        sid = stmt["id"]
        row = {
            "id": sid,
            "problem_status": problem["status"],
            "kind": stmt["kind"],
            "mutation": stmt["mutation"],
            "auto_proved": not blocks[(sid, "prove")].errors,
            "auto_refuted": not blocks[(sid, "refute")].errors,
            "plausible": classify_plausible(blocks[(sid, "plausible")]),
        }
        if stmt["kind"] != "faithful":
            row["auto_imp"] = not blocks[(sid, "imp")].errors
            row["auto_weak"] = not blocks[(sid, "weak")].errors
        row["flagged_without_reference"] = (
            (row["auto_proved"] and problem["status"] == "open")
            or row["auto_refuted"]
            or row["plausible"] == "counterexample"
        )
        rows.append(row)

    RESULTS.mkdir(exist_ok=True)
    (RESULTS / "flags.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    (RESULTS / "flags.md").write_text(render(rows), encoding="utf-8")
    print(render(rows))


def relation_recovered(r: dict) -> bool | None:
    """Did automation prove the direction(s) that define the variant's label?"""
    k = r["kind"]
    if k == "equivalent":
        return r["auto_imp"] and r["auto_weak"]
    if k == "stronger":
        return r["auto_imp"]
    if k == "weaker":
        return r["auto_weak"]
    return None


def render(rows: list[dict]) -> str:
    by_kind = defaultdict(list)
    for r in rows:
        by_kind[r["kind"]].append(r)

    out = ["# Cheap flags: results", ""]
    out.append("| Kind | n | proved by automation | refuted by automation | plausible counterexample | flagged (no reference) |")
    out.append("|---|---|---|---|---|---|")
    for k in KIND_ORDER:
        rs = by_kind.get(k, [])
        if not rs:
            continue
        out.append(
            f"| {k} | {len(rs)} | {sum(r['auto_proved'] for r in rs)} | {sum(r['auto_refuted'] for r in rs)} "
            f"| {sum(r['plausible'] == 'counterexample' for r in rs)} | {sum(r['flagged_without_reference'] for r in rs)} |"
        )

    out += ["", "With the reference statement available, did automation prove the relation that defines the label?", ""]
    out.append("| Kind | n | relation recovered |")
    out.append("|---|---|---|")
    for k in ["equivalent", "stronger", "weaker"]:
        rs = by_kind.get(k, [])
        if rs:
            out.append(f"| {k} | {len(rs)} | {sum(bool(relation_recovered(r)) for r in rs)} |")

    out += ["", "## Per statement", ""]
    out.append("| Statement | Kind | Mutation | proved | refuted | plausible | S → orig | orig → S |")
    out.append("|---|---|---|---|---|---|---|---|")
    mark = {True: "✓", False: "·", None: ""}
    for r in rows:
        out.append(
            f"| `{r['id']}` | {r['kind']} | {r['mutation']} | {mark[r['auto_proved']]} | {mark[r['auto_refuted']]} "
            f"| {r['plausible']} | {mark[r.get('auto_imp')]} | {mark[r.get('auto_weak')]} |"
        )
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    main()

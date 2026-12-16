# Tuning cheap_refute

## Predictions before tuning

At `c9dfc4c`, the checker refutes **3/12** false statements
(`legendre/precedence`, `odd_perfect/allDivisors`, `lehmer/droppedBound`).
None of the 10 faithful, 10 equivalent or 4 stronger statements is flagged.
Keep these denominators fixed throughout. Count only Lean refutations for
recall and any flag without a reference for false alarms.

* Round 1. Try 0 through 3 as inputs to a universal claim. I expect
  `legendre/droppedPositivity` to simplify at zero. I expect
  `collatz/droppedPositivity` to resist simplification because the
  iteration count is unknown.
* Round 2. I expect integer arithmetic to add `bertrand/strictUpper` at
  one. I expect `goldbach/offByOne` to remain difficult because the
  witnesses need lower bounds from primality.
* Hold-out. I predict a hit on `goldbach/droppedBound` in round 1 if
  simplification reduces a sum of naturals equal to zero to two zeros.
  This is an unseen mutation of a known problem, not an unseen family.

The hold-out and certificate are registered before any tactic edits.
Keep full reports sealed until the second tactic is fixed. During tuning,
inspect only the original 45 rows, excluding the hold-out from totals as well.
Keep the 200,000-heartbeat budget and the other checks unchanged.

| Stage | Change | Refuted (original 12) | False alarms | Hold-out |
|---|---|---:|---:|---|
| Baseline | Original tactics | 3/12 (25.0%) | 0/24 | Miss |
| Round 1 | Specialize at 0, 1, 2, 3 and simplify | 4/12 (33.3%) | 0/24 | Miss |
| Round 2 | Extract a witness and run `omega` | 5/12 (41.7%) | 0/24 | Miss |

## Results

Round 1 adds `legendre/droppedPositivity`. At zero the interval contains
no natural number. For `bertrand/strictUpper`, specializing at one and
simplifying leaves `∃ p, Nat.Prime p ∧ 1 < p ∧ p ≤ 1`. The contradiction
becomes linear arithmetic once the witness is in scope.

Round 2 adds `bertrand/strictUpper`. No previously detected case was lost.
Neither fallback uses a statement name, a benchmark label or a certificate.

**The hold-out prediction failed.** At zero, Goldbach requires two primes
whose sum is zero. The certificate uses a lower bound from primality.
The new arithmetic step extracts one witness and supplies no facts about
primes. The original set gained two hits, but this example gives no evidence
of transfer to that mutation. One miss alone cannot establish overfitting.
A stronger test would reserve several entire problem families before tuning.

## Audit trail

The [prediction push](https://github.com/yihhuowei/NearMiss/actions/runs/49801046296)
preceded the [first tactic push](https://github.com/yihhuowei/NearMiss/actions/runs/49803684409).
GitHub Actions records the pushes and checks builds and certificates.
The scores come from local runs. Each stage ran all 46 statements.
The first two reports were redirected to files and scored with
`goldbach/droppedBound` excluded before looking at any totals. The three
hold-out outcomes were read only after the final tactic was fixed.

To reproduce, run the commands below at `be386ae`, `c5e5f6b` and the
commit adding round 2. Regenerate the reports at each revision because
only the final commit updates the tracked reports.

```bash
lake build && python3 scripts/check_labels.py && python3 scripts/flags.py
```

In `results/flags.json`, count `auto_refuted` for the original false
statements, and `flagged_without_reference` for the 24 controls. The
[full report](results/flags.md) includes the extra false statement (5/13).

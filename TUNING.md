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
| Baseline | Original tactics | 3/12 | 0/24 | Sealed |
| Round 1 | Specialize at 0, 1, 2, 3 and simplify | 4/12 | 0/24 | Sealed |

Round 1 adds `legendre/droppedPositivity`. At zero the interval contains
no natural number. For `bertrand/strictUpper`, specializing at one and
simplifying leaves `∃ p, Nat.Prime p ∧ 1 < p ∧ p ≤ 1`. The contradiction
becomes linear arithmetic once the witness is in scope.

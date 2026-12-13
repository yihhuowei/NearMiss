import Mathlib

/-!
# Odd perfect numbers (open)

There is no odd perfect number.
-/

namespace NearMiss.OddPerfect

/-- Faithful statement, using Mathlib's `Nat.Perfect`. -/
def orig : Prop :=
  ∀ n : ℕ, Odd n → ¬ n.Perfect

/-- **Equivalent.** The `σ(n) = 2n` form. -/
def sigmaForm : Prop :=
  ∀ n : ℕ, Odd n → ∑ d ∈ n.divisors, d ≠ 2 * n

theorem sigmaForm_iff : sigmaForm ↔ orig := by
  constructor
  · intro h n hn hp
    have hpos : 0 < n := hn.pos
    exact h n hn ((Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hp)
  · intro h n hn hs
    have hpos : 0 < n := hn.pos
    exact h n hn ((Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr hs)

/-- **False (definition slip).** Summing *all* divisors, including `n`, and comparing with
`n`. Then `n = 1` is a counterexample, so Lean "disproves" the conjecture. -/
def allDivisors : Prop :=
  ∀ n : ℕ, Odd n → ∑ d ∈ n.divisors, d ≠ n

theorem not_allDivisors : ¬ allDivisors :=
  fun h => h 1 odd_one (by simp)

end NearMiss.OddPerfect

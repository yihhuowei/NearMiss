import Mathlib

/-!
# Erdős–Straus conjecture (open)

For every `n ≥ 2`, `4 / n = 1 / x + 1 / y + 1 / z` has a solution in positive integers.
-/

namespace NearMiss.ErdosStraus

/-- Faithful statement, with the equation in `ℚ`. -/
def orig : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z

/-- **Trivially true (convention trap).** The same equation in `ℕ`, where `/` rounds down:
for `n ≥ 5` both sides are `0` with `x = y = z = 2`. -/
def natDivision : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 / n = 1 / x + 1 / y + 1 / z

theorem natDivision_holds : natDivision := by
  intro n hn
  by_cases h5 : 5 ≤ n
  · refine ⟨2, 2, 2, by norm_num, by norm_num, by norm_num, ?_⟩
    simp [Nat.div_eq_of_lt (show 4 < n by omega)]
  · interval_cases n
    · exact ⟨1, 1, 2, by decide⟩
    · exact ⟨1, 2, 2, by decide⟩
    · exact ⟨1, 2, 2, by decide⟩

/-- Clearing denominators, for positive values. -/
theorem key (n x y z : ℕ) (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 : ℚ) / n = 1 / x + 1 / y + 1 / z ↔
      4 * x * y * z = n * (y * z + x * z + x * y) := by
  have hn' : (n : ℚ) ≠ 0 := by positivity
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

/-- **Equivalent.** Denominators cleared, everything in `ℕ`. -/
def cleared : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

theorem cleared_iff : cleared ↔ orig := by
  constructor
  · intro h n hn
    obtain ⟨x, y, z, hx, hy, hz, e⟩ := h n hn
    exact ⟨x, y, z, hx, hy, hz, (key n x y z (by omega) hx hy hz).mpr e⟩
  · intro h n hn
    obtain ⟨x, y, z, hx, hy, hz, e⟩ := h n hn
    exact ⟨x, y, z, hx, hy, hz, (key n x y z (by omega) hx hy hz).mp e⟩

end NearMiss.ErdosStraus

import Mathlib

/-!
# Legendre's conjecture (open)

For every `n ≥ 1` there is a prime strictly between `n²` and `(n + 1)²`.
-/

namespace NearMiss.Legendre

/-- Faithful statement. -/
def orig : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- **Equivalent.** Interval notation and `0 < n`. -/
def intervalForm : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime

theorem intervalForm_iff : intervalForm ↔ orig := by
  constructor
  · intro h n hn
    obtain ⟨p, ⟨h1, h2⟩, hp⟩ := h n (by omega)
    exact ⟨p, hp, h1, h2⟩
  · intro h n hn
    obtain ⟨p, hp, h1, h2⟩ := h n (by omega)
    exact ⟨p, ⟨h1, h2⟩, hp⟩

/-- **False (operator precedence).** `n + 1 ^ 2` parses as `n + (1 ^ 2) = n + 1`, so the
interval `(n², n + 1)` is empty. A disproof of this is not a disproof of Legendre. -/
def precedence : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < n + 1 ^ 2

theorem not_precedence : ¬ precedence := by
  intro h
  obtain ⟨p, -, h1, h2⟩ := h 1 le_rfl
  norm_num at h1 h2; omega

/-- **False (dropped hypothesis).** Without `1 ≤ n`, the case `n = 0` asks for a prime in
`(0, 1)`. -/
def droppedPositivity : Prop :=
  ∀ n : ℕ, ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem not_droppedPositivity : ¬ droppedPositivity := by
  intro h
  obtain ⟨p, hp, -, h2⟩ := h 0
  have := hp.two_le
  norm_num at h2; omega

theorem droppedPositivity_imp : droppedPositivity → orig :=
  fun h n _ => h n

/-- **Stronger.** Half of Oppermann's conjecture: a prime in `(n², n² + n)` for `n > 1`. -/
def oppermannUpper : Prop :=
  ∀ n : ℕ, 1 < n → ∃ p, p.Prime ∧ n ^ 2 < p ∧ p < n ^ 2 + n

theorem oppermannUpper_imp : oppermannUpper → orig := by
  intro h n hn
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · obtain ⟨p, hp, h2, h3⟩ := h n h1
    exact ⟨p, hp, h2, by nlinarith⟩
  · obtain rfl : n = 1 := by omega
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩

end NearMiss.Legendre

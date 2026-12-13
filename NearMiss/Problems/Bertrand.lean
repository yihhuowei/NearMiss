import Mathlib

/-!
# Bertrand's postulate (solved; positive control)

For every `n ≥ 1` there is a prime `p` with `n < p ≤ 2n`. Chebyshev proved it in 1852 and
Mathlib has a proof, so this problem checks that the flags do not fire on a correct,
proved statement.
-/

namespace NearMiss.Bertrand

/-- Faithful statement. -/
def orig : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p, p.Prime ∧ n < p ∧ p ≤ 2 * n

theorem orig_holds : orig :=
  fun n hn => Nat.exists_prime_lt_and_le_two_mul n (by omega)

/-- **False (off by one).** Strict `p < 2n` fails at `n = 1`. -/
def strictUpper : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n

theorem not_strictUpper : ¬ strictUpper := by
  intro h
  obtain ⟨p, -, h1, h2⟩ := h 1 one_pos
  omega

/-- **Stronger (and also true).** Strict `p < 2n` for `n > 1`, since `2n` is not prime. -/
def strictForLarge : Prop :=
  ∀ n : ℕ, 1 < n → ∃ p, p.Prime ∧ n < p ∧ p < 2 * n

theorem strictForLarge_imp : strictForLarge → orig := by
  intro h n hn
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · obtain ⟨p, hp, h2, h3⟩ := h n h1
    exact ⟨p, hp, h2, h3.le⟩
  · obtain rfl : n = 1 := by omega
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩

theorem strictForLarge_holds : strictForLarge := by
  intro n hn
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  refine ⟨p, hp, h1, lt_of_le_of_ne h2 ?_⟩
  rintro rfl
  exact Nat.not_prime_mul (by norm_num) (by omega) hp

end NearMiss.Bertrand

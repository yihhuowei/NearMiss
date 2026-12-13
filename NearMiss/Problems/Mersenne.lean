import Mathlib

/-!
# Infinitely many Mersenne primes (open)
-/

namespace NearMiss.Mersenne

/-- Faithful statement. -/
def orig : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ (2 ^ p - 1).Prime

/-- **Equivalent.** Mathlib's `mersenne p` unfolds to `2 ^ p - 1`. -/
def mathlibMersenne : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ (mersenne p).Prime

theorem mathlibMersenne_iff : mathlibMersenne ↔ orig := Iff.rfl

/-- **False (parenthesization).** `2 ^ (p - 1)` instead of `2 ^ p - 1`: a power of two is
prime only when it equals 2. -/
def exponentShift : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ (2 ^ (p - 1)).Prime

theorem not_exponentShift : ¬ exponentShift := by
  intro h
  obtain ⟨p, hp, hpr⟩ := h 2
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = m + 2 := ⟨p - 3, by omega⟩
  rw [hm, pow_succ] at hpr
  exact Nat.not_prime_mul (Nat.one_lt_two_pow (by omega)).ne' (by norm_num) hpr

/-- **Different problem (sign slip).** `2 ^ p + 1`: primes of this form force `p` to be a
power of two (Fermat primes), and only five are known. Its relation to the original is
not certified in Lean; the label rests on the literature. -/
def plusOne : Prop :=
  ∀ N : ℕ, ∃ p, N < p ∧ (2 ^ p + 1).Prime

end NearMiss.Mersenne

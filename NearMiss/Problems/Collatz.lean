import Mathlib

/-!
# Collatz conjecture (open)

Iterating `n ↦ n / 2` (n even), `n ↦ 3n + 1` (n odd) from any positive integer reaches 1.
-/

namespace NearMiss.Collatz

/-- One Collatz step. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

theorem iterate_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < step^[k] n := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_pos ih

/-- Faithful statement. -/
def orig : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k, step^[k] n = 1

/-- **Equivalent ("descent" form).** Every `n > 1` eventually drops strictly below itself.
It looks weaker, but strong induction recovers the full conjecture. -/
def descent : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k, step^[k] n < n

theorem descent_iff : descent ↔ orig := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases Nat.lt_or_ge 1 n with h1 | h1
      · obtain ⟨k, hk⟩ := h n h1
        obtain ⟨j, hj⟩ := ih _ hk (iterate_pos hn k)
        exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
      · exact ⟨0, by simp only [Function.iterate_zero, id_eq]; omega⟩
  · intro h n hn
    obtain ⟨k, hk⟩ := h n (by omega)
    exact ⟨k, by omega⟩

/-- **Trivially true (`≤` instead of `<`).** One character away from `descent`:
`k = 0` gives `n ≤ n`. -/
def descentLe : Prop :=
  ∀ n : ℕ, 1 < n → ∃ k, step^[k] n ≤ n

theorem descentLe_holds : descentLe :=
  fun _ _ => ⟨0, le_rfl⟩

/-- **False (dropped hypothesis).** Without `0 < n`, `0` is a fixed point that never
reaches 1. -/
def droppedPositivity : Prop :=
  ∀ n : ℕ, ∃ k, step^[k] n = 1

theorem not_droppedPositivity : ¬ droppedPositivity := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  have h0 : ∀ k, step^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [h0] at hk
  exact absurd hk (by norm_num)

theorem droppedPositivity_imp : droppedPositivity → orig :=
  fun h n _ => h n

/-- **False (quantifier swap).** One number of steps `k` that works for every `n`. -/
def uniformSteps : Prop :=
  ∃ k, ∀ n : ℕ, 0 < n → step^[k] n = 1

theorem not_uniformSteps : ¬ uniformSteps := by
  rintro ⟨k, hk⟩
  have h1 := hk 1 one_pos
  have h2 := hk 2 two_pos
  have : step^[k] 2 = 2 :=
    calc step^[k] 2 = step^[k] (step^[2] 1) := rfl
      _ = step^[k + 2] 1 := (Function.iterate_add_apply step k 2 1).symm
      _ = step^[2 + k] 1 := by rw [Nat.add_comm]
      _ = step^[2] (step^[k] 1) := Function.iterate_add_apply step 2 k 1
      _ = 2 := by rw [h1]; rfl
  omega

end NearMiss.Collatz

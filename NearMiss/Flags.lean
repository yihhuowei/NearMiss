import Mathlib

/-!
# Cheap automatic flags

Generic tactics used by `scripts/flags.py`. None of them knows anything about a particular
problem. If `cheap_close` proves a formal statement of an *open* problem, the statement is
almost surely not the problem: that is the signal these flags look for.
-/

/-- Close a goal with cheap, generic automation: decision procedures, simplification,
`aesop`, and a search over the witnesses `0, 1, 2, 3` for up to two leading existentials. -/
macro "cheap_close" : tactic => `(tactic| first
  | decide
  | (intros; omega)
  | (intros; simp_all; done)
  | (intros; aesop; done)
  | (intros; refine ⟨0, ?_⟩; simp_all; done)
  | (intros; refine ⟨1, ?_⟩; norm_num; done)
  | (intros; refine ⟨2, ?_⟩; norm_num; done)
  | (intros; refine ⟨3, ?_⟩; norm_num; done)
  | (intros; refine ⟨0, 0, ?_⟩; simp_all; done)
  | (intros; refine ⟨2, 2, ?_⟩; norm_num; done))

/-- Refute a goal `¬ P` with the same generic automation, after pushing the negation in. -/
macro "cheap_refute" : tactic => `(tactic| first
  | decide
  | (intro h; simp_all; done)
  | (push_neg; cheap_close))

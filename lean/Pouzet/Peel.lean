import Pouzet.SAdefs

/-! Restriction and the degree of a nonzero nilpotent. -/
namespace Pouzet.SA
open Finset

variable {α K : Type*} [DecidableEq α] [Field K]
set_option linter.unusedSectionVars false

theorem clip_extends {Y Z : Finset α} {f : Finset α → K} (h : Y ⊆ Z)
    (hf : clip Y f = 0) : clip Z f = 0 := by
  funext I
  by_cases hi : Disjoint I Z
  · have hi' := Disjoint.mono_right h hi
    simpa [clip,hi,hi'] using congrFun hf I
  · simp [clip,hi]

theorem clip_join {Y Z : Finset α} {f : Finset α → K} (hf : clip Z (clip Y f) = 0) :
    clip (Y ∪ Z) f = 0 := by
  funext I
  by_cases hi : Disjoint I (Y ∪ Z)
  · obtain ⟨h1,h2⟩ := disjoint_union_right.mp hi
    simpa [clip,hi,h1,h2] using congrFun hf I
  · simp [clip,hi]

theorem pureCut {f : Finset α → K} {d : ℕ} (hf : Pure d f) (Y : Finset α) :
    Pure d (clip Y f) := by
  intro I hi
  apply hf
  intro h
  simp [clip,h] at hi

theorem at_empty (f : Finset α → K) (n : ℕ) : pow f n ∅ = (f ∅)^n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,mul,ih,pow_succ']

theorem posdeg {f : Finset α → K} {d n : ℕ} (hf : Pure d f)
    (hz : pow f n = 0) {E : Finset α} (hn : f E ≠ 0) : 0 < d := by
  rw [← hf E hn]
  exact card_pos.mpr (nonempty_iff_ne_empty.mpr (fun he => by
    subst E
    have h := at_empty f n
    rw [hz] at h
    exact pow_ne_zero n hn h.symm))

end Pouzet.SA

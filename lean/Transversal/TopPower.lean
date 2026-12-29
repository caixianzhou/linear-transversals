import Pouzet.Annihilator
import Pouzet.Peel

/-! A last nonzero power and simultaneous representatives of a matching. -/
open Finset
namespace Pouzet.SA
variable {α β K : Type*} [DecidableEq α] [DecidableEq β] [Field K]

omit [DecidableEq β] in
theorem topPower {d n : ℕ} {h : Finset α → K} (hp : Pure d h) (hz : pow h (n+1) = 0) :
    ∃ r ≤ n, pow h (r+1) = 0 ∧ ∃ X, pow h r X ≠ 0 ∧ X.card = d*r := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,hz,∅,?_,by simp⟩
    simp [pow]
  | succ n ih =>
    by_cases h' : pow h (n+1) = 0
    · obtain ⟨r,hr,hh⟩ := ih h'
      exact ⟨r,Nat.le_succ_of_le hr,hh⟩
    obtain ⟨X,hX⟩ := Function.ne_iff.mp h'
    exact ⟨n+1,le_rfl,hz,X,hX,pure_pow hp _ X hX⟩

omit [DecidableEq β] [Field K] in
theorem markOutside (s : Finset β) (E : β → Finset α) (X : Finset α)
    (hne : s.Nonempty) (hout : ∀ i ∈ s, ¬ E i ⊆ X)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    ∃ (T : Finset α) (x : β → α) (R : β → Finset α),
      Disjoint X T ∧ (∀ i ∈ s, x i ∈ T) ∧ (∀ i ∈ s, Disjoint (R i) T) ∧
      (∀ i ∈ s, insert (x i) (R i) = E i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j) := by
  classical
  obtain ⟨b,hb⟩ := hne
  have hex (i : β) : ∃ y, y ∈ E (if i ∈ s then i else b) ∧ y ∉ X :=
    not_subset.mp (hout _ (by split <;> assumption))
  choose x hx using hex
  have key (i : β) (hi : i ∈ s) : x i ∈ E i ∧ x i ∉ X := by
    simpa [hi] using hx i
  refine ⟨s.image x,x,(fun i => (E i).erase (x i)),?_,fun i hi => mem_image_of_mem _ hi,
    ?_,fun i hi => insert_erase (key i hi).1,?_⟩
  · refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy'
    exact (key i hi).2 hy
  · intro i hi
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy'
    by_cases hij : i = j
    · subst j
      exact (mem_erase.mp hy).1 rfl
    exact disjoint_left.mp (hd i hi j hj hij) (mem_erase.mp hy).2 (key j hj).1
  · intro i hi j hj hij
    exact (hd i hi j hj hij).mono (erase_subset _ _) (erase_subset _ _)

end Pouzet.SA

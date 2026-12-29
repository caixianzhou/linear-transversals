import Pouzet.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Matching estimates and extraction of a finite transversal on any ground set. -/

open Finset
namespace Pouzet.SA

variable {α β K : Type*} [DecidableEq α] [Field K]

/-- A matching loses at most one edge per deleted vertex. -/
theorem hitCount (s : Finset β) (E : β → Finset α)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) (Y : Finset α) :
    (s.filter fun i => ¬ Disjoint (E i) Y).card ≤ Y.card := by
  let t := s.filter fun i => ¬ Disjoint (E i) Y
  have hd : (t : Set β).PairwiseDisjoint (fun i => E i ∩ Y) := by
    intro i hi j hj hij
    exact (hdis i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij).mono
      inter_subset_left inter_subset_left
  have hsub : (t.biUnion fun i => E i ∩ Y) ⊆ Y :=
    biUnion_subset_iff_forall_subset.mpr (fun _ _ => inter_subset_right)
  calc
    t.card = ∑ _i ∈ t, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ t, (E i ∩ Y).card := by
      apply sum_le_sum
      intro i hi
      exact one_le_card.mpr (not_disjoint_iff_nonempty_inter.mp (mem_filter.mp hi).2)
    _ = (t.biUnion fun i => E i ∩ Y).card := (card_biUnion hd).symm
    _ ≤ Y.card := card_le_card hsub

/-- Bound the number of full matching edges inside a fixed set. -/
theorem insideCount (s : Finset β) (E : β → Finset α)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) (X : Finset α)
    {d r : ℕ} (hd : ∀ i ∈ s, (E i).card = d+1) (hc : X.card = (d+1)*r) :
    (s.filter fun i => E i ⊆ X).card ≤ r := by
  let t := s.filter fun i => E i ⊆ X
  have hpair : (t : Set β).PairwiseDisjoint E := by
    intro i hi j hj hij
    exact hdis i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
  have hsub : t.biUnion E ⊆ X :=
    biUnion_subset_iff_forall_subset.mpr (fun _ hi => (mem_filter.mp hi).2)
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
  calc
    t.card * (d+1) = ∑ i ∈ t, (E i).card :=
      (sum_const_nat (fun i hi => hd i (mem_filter.mp hi).1)).symm
    _ = (t.biUnion E).card := (card_biUnion hpair).symm
    _ ≤ X.card := card_le_card hsub
    _ = r * (d+1) := hc.trans (Nat.mul_comm _ _)

/-- If every finite matching has bounded size, one of maximum size exists.
The union of its edges covers the support, even on an infinite ground set. -/
theorem coverFromMatching {d b : ℕ} (f : Finset α → K) (hf : Pure (d+1) f)
    (h : ∀ s : Finset (Finset α), (∀ I ∈ s, f I ≠ 0) →
      (∀ I ∈ s, ∀ J ∈ s, I ≠ J → Disjoint I J) → s.card ≤ b) :
    ∃ S : Finset α, S.card ≤ (d+1)*b ∧ ∀ I, f I ≠ 0 → ¬ Disjoint I S := by
  classical
  let Good := fun s : Finset (Finset α) =>
    (∀ I ∈ s, f I ≠ 0) ∧ (∀ I ∈ s, ∀ J ∈ s, I ≠ J → Disjoint I J)
  let sizes := (range (b+1)).filter (fun n => ∃ s, Good s ∧ s.card = n)
  have inSizes (s : Finset (Finset α)) (hs : Good s) : s.card ∈ sizes :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (h s hs.1 hs.2)),s,hs,rfl⟩
  have nonempty : sizes.Nonempty := ⟨_,inSizes ∅ (by simp [Good])⟩
  obtain ⟨n,hn,hmax⟩ := exists_max_image sizes id nonempty
  obtain ⟨s,hs,heq⟩ := (mem_filter.mp hn).2
  let S := s.biUnion id
  refine ⟨S,?_,?_⟩
  · calc
      S.card ≤ ∑ I ∈ s, I.card := card_biUnion_le
      _ = s.card * (d+1) := sum_const_nat (fun I hi => hf I (hs.1 I hi))
      _ ≤ b * (d+1) := Nat.mul_le_mul_right _ (h s hs.1 hs.2)
      _ = (d+1)*b := Nat.mul_comm _ _
  · intro I hi havoid
    have dis (J : Finset α) (hj : J ∈ s) : Disjoint I J :=
      havoid.mono_right (subset_biUnion_of_mem id hj)
    have hnew : I ∉ s := by
      intro hin
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by rw [hf I hi]; omega)
      exact disjoint_left.mp (dis I hin) hx hx
    have hg : Good (insert I s) := by
      constructor
      · intro J hj
        rcases mem_insert.mp hj with rfl|hj
        · exact hi
        · exact hs.1 J hj
      · intro J hj L hl hne
        rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
        · exact (hne rfl).elim
        · exact dis L hl'
        · exact (dis J hj').symm
        · exact hs.2 J hj' L hl' hne
    have hle : (insert I s).card ≤ n := hmax _ (inSizes _ hg)
    rw [card_insert_of_notMem hnew] at hle
    omega

end Pouzet.SA

import Pouzet.ScaleKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-! Disjoint supports of images of distinct monomials, and exact covering cost. -/
open Finset
namespace Pouzet.Scale
variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K] (ω : K)

/-- A subset has two elements precisely in the blocks indexed by I, none elsewhere. -/
def Pattern (I : Finset α) (s : Finset (α × Fin 5)) : Prop :=
  ∀ a, (fiber s a).card = if a ∈ I then 2 else 0

omit [Fintype α] in
theorem Pattern.unique {I J : Finset α} {s : Finset (α × Fin 5)}
    (h : Pattern I s) (h' : Pattern J s) : I = J := by
  ext a
  have e := (h a).symm.trans (h' a)
  by_cases ha : a ∈ I <;> by_cases hb : a ∈ J <;> simp_all

theorem Pattern.card {I : Finset α} {s : Finset (α × Fin 5)} (h : Pattern I s) :
    s.card = 2 * I.card := by
  rw [card_fiber]
  unfold Pattern at h
  simp_rw [h]
  rw [← sum_filter]
  simp [mul_comm]

theorem ker_ne_iff (hw : ω^2 + ω + 1 = 0) (I : Finset α) (s : Finset (α × Fin 5)) :
    ker ω I s ≠ 0 ↔ Pattern I s := by
  unfold ker Pattern
  rw [prod_ne_zero_iff]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro a
  by_cases ha : a ∈ I
  · simp [atom,ha,q_nonzero ω hw]
  · by_cases hu : fiber s a = ∅ <;> simp [atom,ha,hu]

theorem subst_nonzero (hw : ω^2 + ω + 1 = 0) {f : Finset α → K} {s : Finset (α × Fin 5)} :
    subst ω f s ≠ 0 ↔ ∃ I, f I ≠ 0 ∧ Pattern I s := by
  constructor
  · intro h
    obtain ⟨I,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨I, left_ne_zero_of_mul hi, (ker_ne_iff ω hw I s).mp (right_ne_zero_of_mul hi)⟩
  · rintro ⟨I,hf,hi⟩
    unfold subst
    rw [sum_eq_single_of_mem I (mem_univ _)]
    · exact mul_ne_zero hf ((ker_ne_iff ω hw I s).mpr hi)
    · intro J _ hj
      have hz : ker ω J s = 0 := by
        by_contra hn
        exact hj (((ker_ne_iff ω hw J s).mp hn).unique hi)
      rw [hz,mul_zero]

theorem subst_pure (hw : ω^2 + ω + 1 = 0) {m : ℕ} {f : Finset α → K} (hf : Pure m f) :
    Pure (2*m) (subst ω f) := by
  intro s hs
  obtain ⟨I,hfI,hi⟩ := (subst_nonzero ω hw).mp hs
  rw [hi.card, hf I hfI]

theorem subst_ne_zero (hw : ω^2 + ω + 1 = 0) {f : Finset α → K} (hf : f ≠ 0) :
    subst ω f ≠ 0 := by
  obtain ⟨I,hI⟩ := Function.ne_iff.mp hf
  let t : α → Finset (Fin 5) := fun a => if a ∈ I then {0,1} else ∅
  have hpat : Pattern I (assemble t) := by
    intro a
    rw [fiber_assemble]
    by_cases ha : a ∈ I <;> simp [t,ha]
  exact Function.ne_iff.mpr ⟨assemble t, (subst_nonzero ω hw).mpr ⟨I,hI,hpat⟩⟩

/-- Mark precisely the blocks in which at least four of the five vertices have been selected. -/
def heavy (s : Finset (α × Fin 5)) : Finset α :=
  univ.filter fun a => 4 ≤ (fiber s a).card

theorem cost (s : Finset (α × Fin 5)) : 4 * (heavy s).card ≤ s.card := by
  rw [card_fiber]
  calc
    4 * (heavy s).card = ∑ _a ∈ heavy s, (4 : ℕ) := by simp [mul_comm]
    _ ≤ ∑ a ∈ heavy s, (fiber s a).card :=
      sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ ≤ ∑ a, (fiber s a).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _

theorem misses {s : Finset (α × Fin 5)} {I : Finset α} (h : Disjoint I (heavy s)) :
    ∃ t, Pattern I t ∧ Disjoint t s := by
  have pick : ∀ a : α, ∃ u : Finset (Fin 5),
      u.card = (if a ∈ I then 2 else 0) ∧ u ⊆ (fiber s a)ᶜ := by
    intro a
    by_cases ha : a ∈ I
    · have hsmall : ¬ 4 ≤ (fiber s a).card := fun he =>
        disjoint_left.mp h ha (mem_filter.mpr ⟨mem_univ _,he⟩)
      have hbig : 2 ≤ ((fiber s a)ᶜ).card := by
        rw [card_compl,Fintype.card_fin]
        omega
      obtain ⟨u,hu,he⟩ := exists_subset_card_eq hbig
      exact ⟨u,by rw [ite_eq_left ha, he],hu⟩
    · exact ⟨∅,by simp [ha],empty_subset _⟩
  choose t ht using pick
  refine ⟨assemble t, ?_, disjoint_left.mpr ?_⟩
  · intro a
    rw [fiber_assemble]
    exact (ht a).1
  · rintro ⟨a,b⟩ hab hs
    exact mem_compl.mp ((ht a).2 (mem_assemble.mp hab)) (mem_fiber.mpr hs)


theorem covers_in (hw : ω^2 + ω + 1 = 0) {f g : Finset α → K} {s : Finset (α × Fin 5)}
    (h : Covers (subst ω f) (subst ω g) s) : Covers f g (heavy s) := by
  intro I hI hd
  obtain ⟨t,ht,hm⟩ := misses hd
  apply h t _ hm
  rcases hI with hf|hg
  · exact Or.inl ((subst_nonzero ω hw).mpr ⟨I,hf,ht⟩)
  · exact Or.inr ((subst_nonzero ω hw).mpr ⟨I,hg,ht⟩)

private def takeFour (T : Finset α) : Finset (α × Fin 5) :=
  assemble fun a => if a ∈ T then {0,1,2,3} else ∅

private theorem takeFour_card (T : Finset α) : (takeFour T).card = 4 * T.card := by
  rw [takeFour, card_assemble]
  have he (a : α) :
      (if a ∈ T then ({0,1,2,3} : Finset (Fin 5)) else ∅).card =
        (if a ∈ T then 4 else 0) := by
    by_cases h : a ∈ T <;> simp [h]
  simp_rw [he]
  rw [← sum_filter]
  simp [mul_comm]

private theorem lifts_hit {I T : Finset α} {s : Finset (α × Fin 5)}
    (hp : Pattern I s) (ht : ¬ Disjoint I T) : ¬ Disjoint s (takeFour T) := by
  obtain ⟨a,ha,ht'⟩ := not_disjoint_iff.mp ht
  intro hd
  have hdis : Disjoint (fiber s a) (fiber (takeFour T) a) :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (mem_fiber.mp hx) (mem_fiber.mp hy)
  have hc : (fiber s a ∪ fiber (takeFour T) a).card ≤ Fintype.card (Fin 5) := card_le_univ _
  rw [card_union_of_disjoint hdis, hp a, ite_eq_left ha, takeFour, fiber_assemble,
      ite_eq_left ht', Fintype.card_fin] at hc
  exact (by decide : ¬ (2 + ({0,1,2,3} : Finset (Fin 5)).card ≤ 5)) hc

theorem covers_out (hw : ω^2 + ω + 1 = 0) {f g : Finset α → K} {T : Finset α}
    (h : Covers f g T) :
    ∃ s, Covers (subst ω f) (subst ω g) s ∧ s.card = 4*T.card := by
  refine ⟨takeFour T,?_,takeFour_card T⟩
  intro s hs
  rcases hs with hf|hg
  · obtain ⟨I,hI,hp⟩ := (subst_nonzero ω hw).mp hf
    exact lifts_hit hp (h I (Or.inl hI))
  · obtain ⟨I,hI,hp⟩ := (subst_nonzero ω hw).mp hg
    exact lifts_hit hp (h I (Or.inr hI))

end Pouzet.Scale

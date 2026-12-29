import Pouzet.SAdefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Pi

/-! Product rule for the link of a prescribed subset after clipping.
On the complement of Y, subsets of J ∪ s split uniquely between J and s. -/
open Finset
namespace Pouzet.SA
variable {α K : Type*} [DecidableEq α] [Field K]

theorem link_mul (Y J : Finset α) (f g : Finset α → K) (hj : J ⊆ Y) :
    clip Y (deriv J (mul f g)) =
      ∑ I ∈ J.powerset, mul (clip Y (deriv I f)) (clip Y (deriv (J \ I) g)) := by
  funext s
  rw [sum_apply]
  by_cases hs : Disjoint s Y
  · have sj : Disjoint s J := hs.mono_right hj
    rw [clip, ite_eq_left hs, deriv, ite_eq_left sj]
    simp only [mul]
    rw [← sum_product']
    symm
    refine sum_bij' (fun p _ => p.1 ∪ p.2) (fun V _ => (V ∩ J,V ∩ s))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨I,T⟩ hp
      obtain ⟨hi,ht⟩ := mem_product.mp hp
      exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hi) (mem_powerset.mp ht))
    · intro V _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,mem_powerset.mpr inter_subset_right⟩
    · rintro ⟨I,T⟩ hp
      obtain ⟨hi,ht⟩ := mem_product.mp hp
      have ij := mem_powerset.mp hi
      have ts := mem_powerset.mp ht
      apply Prod.ext
      · change (I ∪ T) ∩ J = I
        rw [inter_comm,inter_union_distrib_left,inter_comm J I,inter_eq_left.mpr ij,
          disjoint_iff_inter_eq_empty.mp (sj.symm.mono_right ts), union_empty]
      · change (I ∪ T) ∩ s = T
        rw [inter_comm,inter_union_distrib_left,inter_comm s T,inter_eq_left.mpr ts,
          disjoint_iff_inter_eq_empty.mp (sj.mono_right ij), empty_union]
    · intro V hv
      change V ∩ J ∪ V ∩ s = V
      rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hv)]
    · rintro ⟨I,T⟩ hp
      obtain ⟨hi,ht⟩ := mem_product.mp hp
      have ij := mem_powerset.mp hi
      have ts := mem_powerset.mp ht
      have hd : Disjoint T Y := hs.mono_left ts
      have he : Disjoint (s \ T) Y := hs.mono_left sdiff_subset
      have hpart : (J ∪ s) \ (I ∪ T) = J \ I ∪ s \ T := by
        ext x
        simp only [mem_sdiff,mem_union]
        have h1 : x ∈ I → x ∈ J := fun h => ij h
        have h2 : x ∈ T → x ∈ s := fun h => ts h
        have h3 : x ∈ s → x ∉ J := fun h => disjoint_left.mp sj h
        grind
      simp only [clip,deriv,ite_eq_left hd,ite_eq_left he,ite_eq_left (hd.mono_right (ij.trans hj)),
        ite_eq_left (he.mono_right (sdiff_subset.trans hj)),hpart]
  · rw [clip, ite_eq_right hs]
    symm
    apply sum_eq_zero
    intro I _
    unfold mul
    apply sum_eq_zero
    intro T _
    by_cases ht : Disjoint T Y
    · have he : ¬ Disjoint (s \ T) Y := by
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hs
        exact not_disjoint_iff.mpr ⟨x,mem_sdiff.mpr ⟨hx,disjoint_left.mp ht.symm hy⟩,hy⟩
      simp [clip,he]
    · simp [clip,ht]

end Pouzet.SA

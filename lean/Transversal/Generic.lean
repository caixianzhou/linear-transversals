import Pouzet.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
Over an infinite field, a single linear combination can retain any specified
finite list of coordinates in the union of the supports. The index and
coordinate types need not be finite. A second statement records preservation
of homogeneity and of a common annihilator under disjoint convolution.
-/
open Finset
namespace Pouzet

theorem generic_combination {ι β K : Type*} [Field K] [Infinite K]
    (I : Finset ι) (X : Finset β) (f : ι → β → K)
    (hit : ∀ x ∈ X, ∃ i ∈ I, f i x ≠ 0) :
    ∃ c : ι → K, ∀ x ∈ X, (∑ i ∈ I, c i * f i x) ≠ 0 := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x X hx ih =>
    obtain ⟨c,hc⟩ := ih (fun y hy => hit y (mem_insert_of_mem hy))
    obtain ⟨j,hj,hjx⟩ := hit x (mem_insert_self _ _)
    let V (y : β) := ∑ i ∈ I, c i * f i y
    -- As the j-th coefficient varies, each coordinate forbids at most one value.
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert x X).image fun y => -V y / f j y)
    refine ⟨fun i => c i + if i = j then t else 0, ?_⟩
    intro y hy
    have he :
        (∑ i ∈ I, (c i + if i = j then t else 0) * f i y) = V y + t * f j y := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
      rw [sum_ite_eq', ite_eq_left hj]
    rw [he]
    by_cases h : f j y = 0
    · have hyx : y ≠ x := by intro h'; subst y; exact hjx h
      simpa [h,V] using hc y ((mem_insert.mp hy).resolve_left hyx)
    · intro hz
      apply ht
      refine mem_image.mpr ⟨y,hy,(div_eq_iff h).mpr ?_⟩
      exact (eq_neg_of_add_eq_zero_right hz).symm

theorem generic_annihilator {ι α K : Type*} [DecidableEq α] [Field K] [Infinite K]
    (I : Finset ι) (X : Finset (Finset α)) (f : ι → Finset α → K)
    (W : Finset α → K) {d : ℕ} (hp : ∀ i ∈ I, Pure d (f i))
    (hz : ∀ i ∈ I, ZeroProd (f i) W)
    (hit : ∀ x ∈ X, ∃ i ∈ I, f i x ≠ 0) :
    ∃ L : Finset α → K, Pure d L ∧ ZeroProd L W ∧ ∀ x ∈ X, L x ≠ 0 := by
  obtain ⟨c,hc⟩ := generic_combination I X f hit
  refine ⟨fun x => ∑ i ∈ I, c i * f i x,?_,?_,hc⟩
  · intro x h
    by_contra hcard
    apply h
    refine sum_eq_zero fun i hi => ?_
    have hx : f i x = 0 := by
      by_contra hn
      exact hcard (hp i hi x hn)
    rw [hx,mul_zero]
  · intro s
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← Finset.mul_sum,hz i hi s,mul_zero]

end Pouzet


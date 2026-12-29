import Transversal.Generic
import Pouzet.Link
import Pouzet.Peel

/-! Combining first links on a common deleted set. Each chosen singleton
link annihilates the same power, so one linear combination can witness
all of the designated surviving coefficients. -/
open Finset
namespace Pouzet.SA

theorem combineLinks {α β K : Type*} [DecidableEq α] [Field K] [CharZero K]
    {d r : ℕ} (h : Finset α → K) (hp : Pure (d+1) h)
    (hz : pow h (r+1) = 0) (T : Finset α) (s : Finset β)
    (x : β → α) (R : β → Finset α)
    (hx : ∀ i ∈ s, x i ∈ T) (hr : ∀ i ∈ s, Disjoint (R i) T)
    (hne : ∀ i ∈ s, h (insert (x i) (R i)) ≠ 0) :
    ∃ L : Finset α → K, Pure d L ∧ ZeroProd L (pow (clip T h) r) ∧
      ∀ i ∈ s, L (R i) ≠ 0 := by
  let _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let F (a : α) := clip T (deriv {a} h)
  have pure : ∀ a ∈ T, Pure d (F a) := by
    intro a _
    simpa [F] using pureCut (pure_deriv hp {a}) T
  have ann : ∀ a ∈ T, ZeroProd (F a) (pow (clip T h) r) := by
    intro a ha U
    have minimal : ∀ J : Finset α, J.Nonempty → J ⊂ {a} → clip T (deriv J h) = 0 := by
      intro J hJ hs
      have hpos := card_pos.mpr hJ
      have hlt := card_lt_card hs
      rw [card_singleton] at hlt
      omega
    have eq := congrFun
      (link_pow T {a} h r (singleton_nonempty a) (singleton_subset_iff.mpr ha) minimal) U
    rw [hz] at eq
    have coeff : ((r+1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    have heq : ((r+1 : ℕ) : K) * mul (F a) (pow (clip T h) r) U = 0 :=
      eq.symm.trans (by simp [clip,deriv])
    exact (mul_eq_zero.mp heq).resolve_left coeff
  have hit : ∀ U ∈ s.image R, ∃ a ∈ T, F a U ≠ 0 := by
    intro U hU
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hU
    refine ⟨x i,hx i hi,?_⟩
    have hd : Disjoint (R i) {x i} := (hr i hi).mono_right (singleton_subset_iff.mpr (hx i hi))
    simpa [F,clip,deriv,hr i hi,hd] using hne i hi
  obtain ⟨L,hL,hLW,hX⟩ :=
    generic_annihilator T (s.image R) F (pow (clip T h) r) pure ann hit
  exact ⟨L,hL,hLW,fun i hi => hX (R i) (mem_image_of_mem R hi)⟩

end Pouzet.SA


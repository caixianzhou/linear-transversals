import Pouzet.SAdefs
import Pouzet.LinkProd
import Pouzet.SetAlg

/-!
# Annihilation after deletion of a single support element

Extract the coefficients indexed by subsets of Y. In the coefficient
equation indexed by I, all terms except the one indexed by the empty
subset involve a proper subset of I on the second side. Induction therefore
turns the degree n of the second factor into exponent n + 1 for the first.
-/

open Finset
namespace Pouzet.SA

variable {α K : Type*} [DecidableEq α] [Field K]

private theorem deriv_empty' (f : Finset α → K) : deriv ∅ f = f := by
  funext s
  simp [deriv]

private theorem vanish_links
    (Y : Finset α) (f g : Finset α → K) (hz : ZeroProd f g)
    (k : ℕ) (I : Finset α) (hI : I ⊆ Y) (hk : I.card < k) :
    mul (pow (clip Y f) k) (clip Y (deriv I g)) = 0 := by
  induction k generalizing I with
  | zero => omega
  | succ k ih =>
    have hz' : mul f g = 0 := funext hz
    have he := link_mul Y I f g hI
    have left : clip Y (deriv I (mul f g)) = 0 := by
      rw [hz']
      funext s
      simp [clip,deriv]
    have hid := congrArg (mul (pow (clip Y f) k)) (he.symm.trans left)
    rw [mul_zero, SA.mul_sum, sum_eq_single_of_mem ∅ (empty_mem_powerset _)] at hid
    · rw [deriv_empty', sdiff_empty, ← mul_assoc, mul_comm (pow _ k)] at hid
      exact hid
    intro J hJ hne
    have hs : J ⊆ I := mem_powerset.mp hJ
    have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hlt : (I \ J).card < k := by
      rw [card_sdiff_of_subset hs]
      have hle := card_le_card hs
      omega
    have hy : I \ J ⊆ Y := fun _ hx => hI (mem_sdiff.mp hx).1
    rw [← mul_assoc, mul_comm (pow _ k), mul_assoc, ih _ hy hlt, mul_zero]

/-- If Y is an n-set in the support of a pure n-form, its link on the
complement is the nonzero constant coefficient g(Y). -/
private theorem cancel_top_link {n : ℕ} (h g : Finset α → K) (Y : Finset α)
    (hg : Pure n g) (hy : g Y ≠ 0) (hz : mul h (clip Y (deriv Y g)) = 0) :
    h = 0 := by
  have vanish (t : Finset α) (ht : t ≠ ∅) : clip Y (deriv Y g) t = 0 := by
    by_cases hd : Disjoint t Y
    · have hor : g (Y ∪ t) = 0 := by
        by_contra hn
        have hc := hg _ hn
        rw [card_union_of_disjoint hd.symm, hg _ hy] at hc
        exact ht (card_eq_zero.mp (by omega))
      simp [clip,deriv,hd,hor]
    · simp [clip,hd]
  funext s
  have he := congrFun hz s
  unfold mul at he
  rw [sum_eq_single_of_mem s (mem_powerset.mpr Subset.rfl)] at he
  · simp [clip,deriv,hy] at he
    exact he
  intro t ht hne
  have ne : s \ t ≠ ∅ := fun h0 =>
    hne (Subset.antisymm (mem_powerset.mp ht) (sdiff_eq_empty_iff_subset.mp h0))
  simp [vanish _ ne]

/-- After deleting the points of any nonzero coefficient of g, the clipped
factor f is nilpotent with exponent at most n+1. No homogeneity of f or
characteristic condition is required. -/
theorem annihilator_at {n : ℕ} (f g : Finset α → K) (hg : Pure n g)
    (Y : Finset α) (hy : g Y ≠ 0) (hz : ZeroProd f g) :
    pow (clip Y f) (n+1) = 0 :=
  cancel_top_link _ g Y hg hy
    (vanish_links Y f g hz (n+1) Y Subset.rfl (by rw [hg _ hy]; omega))

theorem annihilator {n : ℕ} (f g : Finset α → K) (hg : Pure n g)
    (hn : g ≠ 0) (hz : ZeroProd f g) :
    ∃ Y : Finset α, Y.card = n ∧ pow (clip Y f) (n+1) = 0 := by
  obtain ⟨Y,hy⟩ := Function.ne_iff.mp hn
  exact ⟨Y, hg _ hy, annihilator_at f g hg Y hy hz⟩

end Pouzet.SA

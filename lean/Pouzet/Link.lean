import Pouzet.LinkProd
import Pouzet.SetAlg

/-! On the first nonvanishing link, the two endpoint terms of the product
rule are the only possible contributions. The power rule follows by induction. -/
open Finset
namespace Pouzet.SA
variable {α K : Type*} [DecidableEq α] [Field K]

private theorem empty_link (f : Finset α → K) : deriv ∅ f = f := by
  funext s
  simp [deriv]

theorem link_mul_minimal (Y J : Finset α) (f g : Finset α → K)
    (hJ : J.Nonempty) (hj : J ⊆ Y)
    (h : ∀ I : Finset α, I.Nonempty → I ⊂ J → clip Y (deriv I f) = 0) :
    clip Y (deriv J (mul f g)) =
      mul (clip Y (deriv J f)) (clip Y g) + mul (clip Y f) (clip Y (deriv J g)) := by
  rw [link_mul Y J f g hj, ← add_sum_erase _ _ (mem_powerset_self J)]
  have hm : (∅ : Finset α) ∈ J.powerset.erase J :=
    mem_erase.mpr ⟨hJ.ne_empty.symm,mem_powerset.mpr (empty_subset _)⟩
  rw [sum_eq_single_of_mem ∅ hm]
  · simp only [show J \ J = ∅ by simp,sdiff_empty,empty_link]
  · intro I hi hn
    obtain ⟨hij,hI⟩ := mem_erase.mp hi
    rw [h I (nonempty_iff_ne_empty.mpr hn)
      (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hI,hij⟩), zero_mul]

private theorem mul_scale_right (f g : Finset α → K) (c : K) :
    mul f (fun s => c * g s) = fun s => c * mul f g s := by
  funext s
  simp only [mul, Finset.mul_sum]
  refine sum_congr rfl fun t _ => ?_
  ring

theorem link_pow (Y J : Finset α) (f : Finset α → K) (r : ℕ)
    (hJ : J.Nonempty) (hj : J ⊆ Y)
    (h : ∀ I : Finset α, I.Nonempty → I ⊂ J → clip Y (deriv I f) = 0) :
    clip Y (deriv J (pow f (r+1))) =
      fun s => ((r+1:ℕ):K) * mul (clip Y (deriv J f)) (pow (clip Y f) r) s := by
  induction r with
  | zero =>
    rw [pow_one, mul_comm, pow_zero_mul]
    simp
  | succ r ih =>
    rw [pow,link_mul_minimal Y J f _ hJ hj h,clip_pow,ih,
      mul_scale_right,←mul_assoc (clip Y f) (clip Y (deriv J f)),
      mul_comm (clip Y f) (clip Y (deriv J f)),mul_assoc]
    funext s
    simp only [Pi.add_apply, Nat.cast_succ, pow]
    ring

end Pouzet.SA

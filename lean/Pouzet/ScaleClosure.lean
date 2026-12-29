import Pouzet.ScaleSupport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp

/-! The root used for the sharp example exists over a single fixed field. -/
open Finset
namespace Pouzet
theorem root_closure (K : Type*) [Field K] [CharZero K] :
    ∃ ω : AlgebraicClosure K, ω ^ 2 + ω + 1 = 0 := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : AlgebraicClosure K) (by decide : 0 < 2)
  refine ⟨(z - 1) / 2, ?_⟩
  calc
    _ = (z^2 + 3) / 4 := by ring
    _ = 0 := by rw [hz, neg_add_cancel, zero_div]

end Pouzet

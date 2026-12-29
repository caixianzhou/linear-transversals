import Transversal.Sharp
import Transversal.FixedDegree
import Transversal.QuadCover

/-! Sharp universal bound, allowing the last nonzero power to be below r. -/
open Finset
namespace Pouzet

theorem quadUpper {α K : Type*} [DecidableEq α] [Field K] [CharZero K]
    {r : ℕ} (q : Finset α → K) (hp : Pure 2 q) (hz : SA.pow q (r+1) = 0) :
    ∃ S : Finset α, S.card ≤ 4*r ∧ Covers q q S := by
  obtain ⟨s,hs,hn,X,hX,_⟩ := SA.topPower hp hz
  obtain ⟨S,ht,hS⟩ := SA.quadTopCover q hp hn X hX
  exact ⟨S,ht.trans (Nat.mul_le_mul_left 4 hs),SA.coverOfClip hS hS⟩

/-- A common bound for all fields and ground sets at a fixed exponent. -/
def QuadBound (r c : ℕ) : Prop :=
  ∀ (α K : Type) [DecidableEq α] [Field K] [CharZero K] (q : Finset α → K),
    Pure 2 q → SA.pow q (r+1) = 0 → ∃ S, S.card ≤ c ∧ Covers q q S

theorem exactQuadratic (r : ℕ) : IsLeast {c | QuadBound r c} (4*r) := by
  constructor
  · intro α K _ _ _ q hp hz
    exact quadUpper q hp hz
  · intro c hc
    obtain ⟨q,hp,_,hz,hc₁,_⟩ := quadSharp r
    obtain ⟨S,hs,hcov⟩ := (show QuadBound r c from hc) _ _ q hp hz
    exact (hc₁ S hcov).trans hs

end Pouzet

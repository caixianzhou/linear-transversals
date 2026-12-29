import Transversal.QuadCover
import Transversal.LinearTail

/-! The special quadratic bound. -/
open Finset
namespace Pouzet.SA

theorem sixBound {α K : Type*} [DecidableEq α] [Field K] [CharZero K]
    {n : ℕ} (f g : Finset α → K) (hf : Pure 2 f) (hg : Pure n g)
    (hnf : f ≠ 0) (hng : g ≠ 0) (hz : ZeroProd f g) :
    ∃ S : Finset α, S.card ≤ 6*n+1 ∧ Covers f g S := by
  obtain ⟨T,hT,ht⟩ := quadFirstFive f g hf hg hng hz
  by_cases hg0 : clip T g = 0
  · exact ⟨T,by omega,coverOfClip ht hg0⟩
  obtain ⟨J,_,_,_,hle,hl,hL,hpzero⟩ := completionLink f g hf hg hnf hz T ht hg0
  have hdl : 2 - J.card ≤ 1 := by omega
  obtain ⟨W,hw,hw'⟩ := linearTail hdl _ _
    hl (pureCut hg T) hL hg0 hpzero
  exact ⟨T ∪ W,(card_union_le _ _).trans (by omega),
    coverOfClip (clip_extends subset_union_left ht) (clip_join hw')⟩

end Pouzet.SA

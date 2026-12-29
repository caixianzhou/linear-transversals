import Transversal.Outside
import Transversal.FixedDegree

/-! Cover the support of the second factor alone when the first is linear.
A small linear support already suffices. Otherwise any n+1 of its points
meet every nonzero coefficient of the second factor. -/

open Finset
namespace Pouzet.SA

theorem linearTail {α K : Type*} [DecidableEq α] [Field K] [CharZero K]
    {d n : ℕ} (hd : d ≤ 1) (L g : Finset α → K)
    (hl : Pure d L) (hg : Pure n g) (nl : L ≠ 0) (ng : g ≠ 0) (hz : ZeroProd L g) :
    ∃ S : Finset α, S.card ≤ n+1 ∧ clip S g = 0 := by
  classical
  obtain ⟨T,_,ht,_⟩ := jointClip 1 n hd L g hl hg nl ng hz
  have h1 : d = 1 := by
    obtain ⟨E,hE⟩ := Function.ne_iff.mp nl
    have hc := hl E hE
    have hn : E ≠ ∅ := by
      intro he
      subst E
      exact hE (by simpa [clip] using congrFun ht ∅)
    have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    omega
  subst d
  let U := T.filter fun i => L {i} ≠ 0
  by_cases small : U.card ≤ n+1
  · have hu : clip U L = 0 := by
      funext I
      by_cases hn : L I = 0
      · simp [clip,hn]
      obtain ⟨i,rfl⟩ := card_eq_one.mp (hl I hn)
      have hi : i ∈ T := by
        by_contra hi
        exact hn (by simpa [clip,hi] using congrFun ht {i})
      have hiU : i ∈ U := mem_filter.mpr ⟨hi,hn⟩
      simp [clip,hiU]
    -- A minimal surviving link would have degree zero.
    obtain ⟨S,hs,_,hsG⟩ := completeCover (m:=0) (b:=0) L g hl hg nl hz U hu
      (fun hd F G hf hg' nf ng' hfg => by
        simpa [jointFactor] using jointClip 0 n hd F G hf hg' nf ng' hfg)
    exact ⟨S,by omega,hsG⟩
  obtain ⟨S,hsub,hsize⟩ := exists_subset_card_eq (show n+1 ≤ U.card by omega)
  refine ⟨S,hsize.le,?_⟩
  funext Y
  by_cases hY : Disjoint Y S
  · have hy : g Y = 0 := by
      by_contra hne
      have hpow := annihilator_at L g hg Y hne hz
      have hcoeff (i) (hi : i ∈ S) : clip Y L {i} ≠ 0 := by
        have hiy : i ∉ Y := fun h => disjoint_left.mp hY h hi
        simpa [clip,hiy] using (mem_filter.mp (hsub hi)).2
      have hb := linearNilMatching (clip Y L) (pureCut hl Y) hpow S
        (fun i => {i}) hcoeff (by intro i _ j _ hij; simp [hij])
      omega
    simp [clip,hy]
  · simp [clip,hY]

end Pouzet.SA


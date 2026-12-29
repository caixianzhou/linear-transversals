import Transversal.LinkMatching

/-! A linear nilpotent of exponent at most n+1 has at most n nonzero
coordinates. Apply this to matchings outside a coefficient of the
last nonzero quadratic power. -/

open Finset
namespace Pouzet.SA

variable {α β K : Type*} [DecidableEq α] [Field K] [CharZero K]

/-- Use single-coordinate links at the last nonzero linear power. -/
theorem linearNilMatching {n : ℕ} (L : Finset α → K)
    (hp : Pure 1 L) (hz : pow L (n+1) = 0)
    (s : Finset β) (R : β → Finset α) (hne : ∀ i ∈ s, L (R i) ≠ 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)) :
    s.card ≤ n := by
  obtain ⟨r,hr,hz',X,hX,hc⟩ := topPower hp hz
  have hit : ∀ i ∈ s, ¬ Disjoint (R i) X := by
    intro i hi hiX
    have h1 : (R i).card = 1 := hp _ (hne i hi)
    obtain ⟨a,ha⟩ := card_eq_one.mp h1
    have hzA : Disjoint X {a} := ha ▸ hiX.symm
    have hmin : ∀ J : Finset α, J.Nonempty → J ⊂ {a} → clip {a} (deriv J L) = 0 := by
      intro J hJ hsub
      have hpos := card_pos.mpr hJ
      have hlt := card_lt_card hsub
      rw [card_singleton] at hlt
      omega
    let c := clip {a} (deriv {a} L)
    have hc0 : c ∅ ≠ 0 := by simpa [c,clip,deriv,ha] using hne i hi
    have hp0 : Pure 0 c := by simpa [c] using pureCut (pure_deriv hp {a}) {a}
    have hw : pow (clip {a} L) r X ≠ 0 := by
      rw [← clip_pow]
      simpa [clip,hzA] using hX
    have e := congrFun (link_pow {a} {a} L r (singleton_nonempty _) Subset.rfl hmin) X
    rw [hz'] at e
    have hz0 : ((r+1:ℕ):K) * mul c (pow (clip {a} L) r) X = 0 :=
      e.symm.trans (by simp [clip,deriv])
    apply (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) _) hz0
    unfold mul
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)),sdiff_empty]
    · exact mul_ne_zero hc0 hw
    · intro J _ hJ
      have : c J = 0 := by
        by_contra h
        exact hJ (card_eq_zero.mp (hp0 _ h))
      simp [this]
  have h := hitCount s R hd X
  rw [filter_true_of_mem hit,hc,one_mul] at h
  exact h.trans hr

/-- After marking T outside X, count disjoint remainders outside both sets.
The map picking a marked neighbor need not be injective. -/
theorem outsideCount {r : ℕ} (h : Finset α → K) (hp : Pure 2 h)
    (hz : pow h (r+1) = 0) (X : Finset α) (hX : pow h r X ≠ 0)
    (T : Finset α) (hxt : Disjoint X T)
    (s : Finset β) (x : β → α) (R : β → Finset α)
    (hx : ∀ i ∈ s, x i ∈ T) (hdR : ∀ i ∈ s, Disjoint (R i) T)
    (hRX : ∀ i ∈ s, Disjoint (R i) X)
    (he : ∀ i ∈ s, h (insert (x i) (R i)) ≠ 0)
    (hR : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)) :
    s.card ≤ 2*r := by
  obtain ⟨L,hl,zl,nl⟩ := combineLinks h hp hz T s x R hx hdR he
  have hw : pow (clip T h) r X ≠ 0 := by
    rw [← clip_pow]
    simpa [clip,hxt] using hX
  have hzL := annihilator_at L _ (pure_pow (pureCut hp T) r) X hw zl
  apply linearNilMatching (clip X L) (pureCut hl X) hzL s R _ hR
  intro i hi
  simpa [clip,hRX i hi] using nl i hi

/-- Bound matchings fully outside X, using that the remaining singletons
are disjoint from X as well as from the set of marked vertices. -/
theorem quadOff {r : ℕ} (h : Finset α → K) (hp : Pure 2 h)
    (hz : pow h (r+1) = 0) (X : Finset α) (hX : pow h r X ≠ 0)
    (s : Finset (Finset α)) (hs : ∀ I ∈ s, clip X h I ≠ 0)
    (hd : ∀ I ∈ s, ∀ J ∈ s, I ≠ J → Disjoint I J) :
    s.card ≤ 2*r := by
  rcases s.eq_empty_or_nonempty with he|he
  · simp [he]
  have hne (I) (hi : I ∈ s) : h I ≠ 0 ∧ Disjoint I X := by
    by_cases ht : Disjoint I X
    · exact ⟨by simpa [clip,ht] using hs I hi, ht⟩
    · exact False.elim (hs I hi (by simp [clip,ht]))
  have hout (I) (hi : I ∈ s) : ¬ I ⊆ X := by
    intro sub
    obtain ⟨hn,dis⟩ := hne I hi
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < I.card by rw [hp I hn]; decide)
    exact disjoint_left.mp dis hx (sub hx)
  obtain ⟨T,x,R,hxt,hx,hdR,heR,hR⟩ := markOutside s id X he hout hd
  refine outsideCount h hp hz X hX T hxt s x R hx hdR ?_ ?_ hR
  · intro I hi
    have sub : R I ⊆ I := by
      have eq : insert (x I) (R I) = I := heR I hi
      exact (subset_insert (x I) (R I)).trans (le_of_eq eq)
    exact (hne I hi).2.mono_left sub
  · intro i hi
    rw [heR i hi]
    exact (hne i hi).1

end Pouzet.SA

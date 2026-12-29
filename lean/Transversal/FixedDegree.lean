import Transversal.LinkMatching

/-! Linear dependence on the second degree, with an explicit factor. -/
open Finset
namespace Pouzet.SA

def jointFactor : ℕ → ℕ
  | 0 => 0
  | d+1 => (d+1)*packingFactor (d+1) + jointFactor d

variable {α K : Type*} [DecidableEq α] [Field K]

/-- A minimal link chosen at a block meeting at least one support member. -/
theorem minimalForF (f : Finset α → K) (Y E : Finset α) (hn : f E ≠ 0)
    (hmeet : ¬ Disjoint E Y) :
    ∃ J : Finset α, J.Nonempty ∧ J ⊆ Y ∧ clip Y (deriv J f) ≠ 0 ∧
      ∀ I : Finset α, I.Nonempty → I ⊂ J → clip Y (deriv I f) = 0 := by
  classical
  let t := Y.powerset.filter fun I => I.Nonempty ∧ clip Y (deriv I f) ≠ 0
  have h : E ∩ Y ∈ t := by
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_,?_⟩
    · obtain ⟨a,ha,hay⟩ := not_disjoint_iff.mp hmeet
      exact ⟨a,mem_inter.mpr ⟨ha,hay⟩⟩
    · intro he
      have h0 := congrFun he (E \ Y)
      have hd : Disjoint (E \ Y) Y := sdiff_disjoint
      have hd' : Disjoint (E \ Y) (E ∩ Y) := hd.mono_right inter_subset_right
      simp only [clip,deriv,ite_eq_left hd,ite_eq_left hd',union_comm (E ∩ Y),
        sdiff_union_inter,Pi.zero_apply] at h0
      exact hn h0
  obtain ⟨J,hj,hmin⟩ := exists_min_image t Finset.card ⟨_,h⟩
  obtain ⟨hj',hne,hNZ⟩ := mem_filter.mp hj
  refine ⟨J,hne,mem_powerset.mp hj',hNZ,?_⟩
  intro I hi hij
  by_contra hh
  exact (card_lt_card hij).not_ge (hmin I (mem_filter.mpr
    ⟨mem_powerset.mpr (hij.1.trans (mem_powerset.mp hj')),hi,hh⟩))


/-- Lemma 4.1. A link of strictly smaller positive degree for the residual pair. -/
theorem completionLink {d n : ℕ} (f g : Finset α → K) (hf : Pure d f)
    (hg : Pure n g) (hnf : f ≠ 0) (hz : ZeroProd f g) (T : Finset α)
    (ht : clip T f = 0) (hg0 : clip T g ≠ 0) :
    ∃ J : Finset α, J.Nonempty ∧ J ⊆ T ∧ 0 < d - J.card ∧ d - J.card < d ∧
      Pure (d - J.card) (clip T (deriv J f)) ∧ clip T (deriv J f) ≠ 0 ∧
      ZeroProd (clip T (deriv J f)) (clip T g) := by
  obtain ⟨E,hE⟩ := Function.ne_iff.mp hnf
  have hmeet : ¬ Disjoint E T := by
    intro hd'
    apply hE
    simpa [clip,hd'] using congrFun ht E
  obtain ⟨J,hJ,hj,hL,hmin⟩ := minimalForF f T E hE hmeet
  have hp' := link_mul_minimal T J f g hJ hj hmin
  have hzero : mul f g = 0 := funext hz
  have hpzero : ZeroProd (clip T (deriv J f)) (clip T g) := by
    rw [hzero,ht,zero_mul,add_zero] at hp'
    intro I
    exact (congrFun hp'.symm I).trans (by simp [clip,deriv])
  have hpos := card_pos.mpr hJ
  have hl := pureCut (pure_deriv hf J) T
  have hd : 0 < d - J.card := by
    obtain ⟨Y,_,hp⟩ := annihilator _ _ (pureCut hg T) hg0 hpzero
    obtain ⟨U,hu⟩ := Function.ne_iff.mp hL
    by_contra hc
    have he := card_eq_zero.mp ((hl U hu).trans (Nat.eq_zero_of_not_pos hc))
    have hn : clip Y (clip T (deriv J f)) U ≠ 0 := by simpa [clip,he] using hu
    exact hc (posdeg (pureCut hl Y) hp hn)
  exact ⟨J,hJ,hj,hd,by omega,hl,hL,hpzero⟩

variable [CharZero K]

omit [CharZero K] in
/-- Complete a transversal of f by applying a smaller-degree statement
to a minimal nonvanishing link. Compare Pouzet (2008), Lemma 2.16. -/
theorem completeCover {m n b : ℕ} (f g : Finset α → K) (hf : Pure (m+1) f)
    (hg : Pure n g) (hnf : f ≠ 0) (hz : ZeroProd f g) (T : Finset α)
    (ht : clip T f = 0)
    (prev : ∀ {d : ℕ}, d ≤ m → ∀ F G : Finset α → K,
      Pure d F → Pure n G → F ≠ 0 → G ≠ 0 → ZeroProd F G →
      ∃ Z : Finset α, Z.card ≤ b ∧ clip Z F = 0 ∧ clip Z G = 0) :
    ∃ S : Finset α, S.card ≤ T.card + b ∧ clip S f = 0 ∧ clip S g = 0 := by
  by_cases hg0 : clip T g = 0
  · exact ⟨T,by omega,ht,hg0⟩
  obtain ⟨J,_,_,_,hle,hl,hL,hpzero⟩ := completionLink f g hf hg hnf hz T ht hg0
  have hdl : m+1 - J.card ≤ m := by omega
  obtain ⟨W,hw,_,hw'⟩ := prev hdl _ _ hl
    (pureCut hg T) hL hg0 hpzero
  exact ⟨T ∪ W,(card_union_le _ _).trans (by omega),
    clip_extends subset_union_left ht,clip_join hw'⟩

theorem jointClip (m n : ℕ) {d : ℕ} (hd : d ≤ m)
    (f g : Finset α → K) (hf : Pure d f) (hg : Pure n g)
    (hnf : f ≠ 0) (hng : g ≠ 0) (hz : ZeroProd f g) :
    ∃ S : Finset α, S.card ≤ jointFactor m * n ∧ clip S f = 0 ∧ clip S g = 0 := by
  induction m generalizing d f g with
  | zero =>
    obtain ⟨Y,_,hp⟩ := annihilator f g hg hng hz
    obtain ⟨E,hE⟩ := Function.ne_iff.mp hnf
    have hcard := hf E hE
    have hem : E = ∅ := card_eq_zero.mp (by omega)
    have hne : clip Y f E ≠ 0 := by simpa [clip,hem] using hE
    have hpos := posdeg (pureCut hf Y) hp hne
    omega
  | succ m ih =>
    by_cases low : d ≤ m
    · obtain ⟨S,hS,hT⟩ := ih low f g hf hg hnf hng hz
      exact ⟨S,hS.trans (Nat.mul_le_mul_right _ (by rw [jointFactor]; omega)),hT⟩
    have de : d = m+1 := by omega
    subst d
    obtain ⟨T,hcost,hh⟩ := coverFromMatching (b:=packingFactor (m+1)*n) f hf
      (fun s hs hp => packing (m+1) n f g hf hg hnf hng hz s id hs hp)
    have ht : clip T f = 0 := by
      funext I
      by_cases hi : Disjoint I T
      · have hj : f I = 0 := by by_contra h; exact hh _ h hi
        simp [clip,hj]
      · simp [clip,hi]
    obtain ⟨S,hS,hfg⟩ := completeCover (b:=jointFactor m*n) f g hf hg hnf hz T ht
      (fun {_} => ih)
    refine ⟨S,hS.trans ?_,hfg⟩
    rw [jointFactor,Nat.add_mul,Nat.mul_assoc]
    exact Nat.add_le_add_right hcost _

omit [CharZero K] in
theorem coverOfClip {f g : Finset α → K} {S : Finset α}
    (hF : clip S f = 0) (hG : clip S g = 0) : Covers f g S := by
  intro t h ht
  rcases h with h | h
  · exact h (by simpa [clip,ht] using congrFun hF t)
  · exact h (by simpa [clip,ht] using congrFun hG t)

/-- Linear in n for each fixed m, on arbitrary ground sets. -/
theorem fixedDegree (m n : ℕ) (f g : Finset α → K) (hf : Pure m f) (hg : Pure n g)
    (hnf : f ≠ 0) (hng : g ≠ 0) (hz : ZeroProd f g) :
    ∃ S : Finset α, S.card ≤ jointFactor m * n ∧ Covers f g S := by
  obtain ⟨S,hS,hF,hG⟩ := jointClip m n le_rfl f g hf hg hnf hng hz
  exact ⟨S,hS,coverOfClip hF hG⟩

end Pouzet.SA

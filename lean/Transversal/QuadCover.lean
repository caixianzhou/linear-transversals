import Transversal.Outside

/-! Outside a support of the top quadratic power, a minimal vertex cover
has a private edge at each of its points. The other endpoints need not
be distinct. Marking them simultaneously bounds the size of the cover. -/

open Finset
namespace Pouzet.SA

variable {α K : Type*} [DecidableEq α] [Field K] [CharZero K]

omit [CharZero K] in
private theorem privateEnds (q : Finset α → K) (hp : Pure 2 q)
    (Z : Finset α) (hz : ∀ I, q I ≠ 0 → ¬ Disjoint I Z) :
    ∃ (C : Finset α) (x : α → α), clip C q = 0 ∧
      ∀ i ∈ C, x i ∉ C ∧ q {x i,i} ≠ 0 := by
  classical
  let Good := fun A : Finset α => ∀ I, q I ≠ 0 → ¬ Disjoint I A
  let options := Z.powerset.filter Good
  have hopt : Z ∈ options := mem_filter.mpr ⟨mem_powerset_self _,hz⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image options Finset.card ⟨Z,hopt⟩
  obtain ⟨hsub,hcover⟩ := mem_filter.mp hC
  have priv (i : α) (hi : i ∈ C) : ∃ a, a ∉ C ∧ q {a,i} ≠ 0 := by
    have bad : ¬ Good (C.erase i) := by
      intro hc
      have he : C.erase i ∈ options :=
        mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i C).trans (mem_powerset.mp hsub)),hc⟩
      exact (card_erase_lt_of_mem hi).not_ge (hmin _ he)
    unfold Good at bad
    push Not at bad
    obtain ⟨I,hI,havoid⟩ := bad
    obtain ⟨y,hy,hyC⟩ := not_disjoint_iff.mp (hcover I hI)
    have hyi : y = i := by
      by_contra h
      exact disjoint_left.mp havoid hy (mem_erase.mpr ⟨h,hyC⟩)
    subst y
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hp I hI)
    rcases mem_insert.mp hy with h|h
    · subst i
      refine ⟨b,fun hb => disjoint_left.mp havoid (by simp : b ∈ ({a,b} : Finset α))
        (mem_erase.mpr ⟨hab.symm,hb⟩),?_⟩
      rwa [pair_comm]
    · have hib := mem_singleton.mp h
      subst i
      exact ⟨a,fun ha => disjoint_left.mp havoid (mem_insert_self _ _)
        (mem_erase.mpr ⟨hab,ha⟩),hI⟩
  have chooseAll (i : α) : ∃ a, i ∈ C → a ∉ C ∧ q {a,i} ≠ 0 := by
    by_cases hi : i ∈ C
    · obtain ⟨a,ha⟩ := priv i hi
      exact ⟨a,fun _ => ha⟩
    · exact ⟨i,fun h => (hi h).elim⟩
  choose x hx using chooseAll
  refine ⟨C,x,?_,hx⟩
  funext I
  by_cases hd : Disjoint I C
  · have : q I = 0 := by
      by_contra hn
      exact hcover I hn hd
    simp [clip,hd,this]
  · simp [clip,hd]

/-- A quadratic of last nonzero power r is covered by at most 4r points. -/
theorem quadTopCover {r : ℕ} (h : Finset α → K) (hp : Pure 2 h)
    (hz : pow h (r+1) = 0) (X : Finset α) (hX : pow h r X ≠ 0) :
    ∃ U : Finset α, U.card ≤ 4*r ∧ clip U h = 0 := by
  obtain ⟨Z,_,hcov⟩ := coverFromMatching (clip X h) (pureCut hp X) (quadOff h hp hz X hX)
  obtain ⟨C,x,hkill,hx⟩ := privateEnds (clip X h) (pureCut hp X) Z hcov
  let T := C.image x
  have priv (i) (hi : i ∈ C) : x i ∉ X ∧ i ∉ X ∧ h {x i,i} ≠ 0 := by
    have p := (hx i hi).2
    by_cases hd : Disjoint ({x i,i} : Finset α) X
    · have he := disjoint_insert_left.mp hd
      exact ⟨he.1,disjoint_singleton_left.mp he.2,by simpa [clip,hd] using p⟩
    · exact (p (by simp [clip,hd])).elim
  have dxt : Disjoint X T := by
    apply disjoint_left.mpr
    intro y hy ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (priv i hi).1 hy
  have dis (i) (hi : i ∈ C) : Disjoint ({i} : Finset α) T := by
    apply disjoint_singleton_left.mpr
    intro hit
    obtain ⟨j,hj,hji⟩ := mem_image.mp hit
    exact (hx j hj).1 (hji.symm ▸ hi)
  have bound : C.card ≤ 2*r := by
    refine outsideCount h hp hz X hX T dxt C x (fun i => {i})
      (fun _ hi => mem_image_of_mem x hi) dis ?_ (fun i hi => (priv i hi).2.2) ?_
    · exact fun i hi => disjoint_singleton_left.mpr (priv i hi).2.1
    · intro i _ j _ hij
      exact disjoint_singleton_left.mpr (fun h => hij (mem_singleton.mp h))
  have hc := pure_pow hp r X hX
  exact ⟨X ∪ C,(card_union_le X C).trans (by omega),clip_join hkill⟩

theorem quadFirstFive {n : ℕ} (f g : Finset α → K) (hf : Pure 2 f)
    (hg : Pure n g) (gnz : g ≠ 0) (hz : ZeroProd f g) :
    ∃ T : Finset α, T.card ≤ 5*n ∧ clip T f = 0 := by
  obtain ⟨Y,hy,hpow⟩ := annihilator f g hg gnz hz
  obtain ⟨r,hr,hz',X,hX,_⟩ := topPower (pureCut hf Y) hpow
  obtain ⟨U,hu,hU⟩ := quadTopCover _ (pureCut hf Y) hz' X hX
  exact ⟨Y ∪ U,(card_union_le Y U).trans (by omega),clip_join hU⟩

end Pouzet.SA

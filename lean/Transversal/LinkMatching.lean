import Transversal.TopPower
import Transversal.Combine
import Transversal.MatchUtil

/-! For a fixed degree the maximum size of a matching is linear
in the degree of any nonzero homogeneous annihilator. -/
open Finset
namespace Pouzet.SA

def packingFactor : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 + (d+1)*packingFactor d

variable {α β K : Type*} [DecidableEq α] [Field K] [CharZero K]

/-- No cardinality assumption on the ground set. Only the matching is finite. -/
theorem packing (d n : ℕ) (f g : Finset α → K) (hf : Pure d f) (hg : Pure n g)
    (fnz : f ≠ 0) (gnz : g ≠ 0) (hz : ZeroProd f g)
    (s : Finset β) (E : β → Finset α) (hs : ∀ i ∈ s, f (E i) ≠ 0)
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    s.card ≤ packingFactor d * n := by
  induction d generalizing n f g s E with
  | zero =>
    obtain ⟨Y,_,hp⟩ := annihilator f g hg gnz hz
    obtain ⟨D,hD⟩ := Function.ne_iff.mp fnz
    have he : D = ∅ := card_eq_zero.mp (hf _ hD)
    have hn : clip Y f D ≠ 0 := by simpa [clip,he] using hD
    exact False.elim ((lt_irrefl 0) (posdeg (pureCut hf Y) hp hn))
  | succ d ih =>
    obtain ⟨Y,hY,hpow⟩ := annihilator f g hg gnz hz
    let h := clip Y f
    have hp : Pure (d+1) h := pureCut hf Y
    obtain ⟨r,hr,hrzero,X,hX,hcard⟩ := topPower hp hpow
    let p := s.filter (fun i => Disjoint (E i) Y)
    have hps : p ⊆ s := filter_subset _ _
    have bound₁ : s.card ≤ n + p.card := by
      have a := hitCount s E dis Y
      have b := card_filter_add_card_filter_not (s := s) (fun i => Disjoint (E i) Y)
      unfold p
      omega
    have pd (i) (hi : i ∈ p) (j) (hj : j ∈ p) (ne : i ≠ j) :=
      dis i (hps hi) j (hps hj) ne
    have phe (i) (hi : i ∈ p) : h (E i) ≠ 0 := by
      have hi' := mem_filter.mp hi
      simpa [h,clip,hi'.2] using hs i hi'.1
    let t := p.filter (fun i => ¬ E i ⊆ X)
    have htp : t ⊆ p := filter_subset _ _
    have bound₂ : p.card ≤ r + t.card := by
      have a := insideCount p E pd X (fun i hi => hp _ (phe i hi)) hcard
      have b := card_filter_add_card_filter_not (s := p) (fun i => E i ⊆ X)
      unfold t
      omega
    have bound₃ : t.card ≤ packingFactor d * ((d+1)*r) := by
      rcases t.eq_empty_or_nonempty with ht | ht
      · simp [ht]
      obtain ⟨T,x,R,hxt,hx,hdR,heR,hR⟩ := markOutside t E X ht
        (fun i hi => (mem_filter.mp hi).2)
        (fun i hi j hj => pd i (htp hi) j (htp hj))
      obtain ⟨L,hl,zl,nl⟩ := combineLinks h hp hrzero T t x R hx hdR (fun i hi => by
        rw [heR i hi]
        exact phe i (htp hi))
      have hnW : pow (clip T h) r ≠ 0 := by
        rw [← clip_pow]
        exact Function.ne_iff.mpr ⟨X,by simpa [clip,hxt] using hX⟩
      obtain ⟨i,hi⟩ := ht
      have hnL : L ≠ 0 := Function.ne_iff.mpr ⟨R i,nl i hi⟩
      exact ih ((d+1)*r) L _ hl (pure_pow (pureCut hp T) r) hnL hnW zl t R nl hR
    calc
      s.card ≤ n + r + packingFactor d * ((d+1)*r) := by omega
      _ ≤ n + n + packingFactor d * ((d+1)*n) := by
        exact Nat.add_le_add (Nat.add_le_add_left hr _)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr))
      _ = packingFactor (d+1)*n := by rw [packingFactor]; ring

end Pouzet.SA

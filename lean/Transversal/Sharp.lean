import Pouzet.ScaleClosure
import Pouzet.SetAlg

/-!
# Attainment for every nilpotence index

The all-ones linear form on r vertices is sent to a sum of r disjoint
five-point quadratics. The proof keeps track of the constant coefficient
and hence includes the empty family of blocks.
-/
open Finset
namespace Pouzet

/-- Coefficients of a power of any linear form, on arbitrary ground sets. -/
theorem SA.linearCoeff {α K : Type*} [DecidableEq α] [Field K]
    (L : Finset α → K) (hp : Pure 1 L) (n : ℕ) (S : Finset α) (hc : S.card = n) :
    SA.pow L n S = (n.factorial : K) * ∏ i ∈ S, L {i} := by
  induction n generalizing S with
  | zero =>
    have he := card_eq_zero.mp hc
    simp [he,SA.pow]
  | succ n ih =>
    have hsub : powersetCard 1 S ⊆ S.powerset := fun _ h =>
      mem_powerset.mpr (mem_powersetCard.mp h).1
    rw [SA.pow, SA.mul, ← sum_subset hsub]
    · rw [powersetCard_one, sum_map]
      change (∑ i ∈ S, L {i} * SA.pow L n (S \ {i})) = _
      calc
        _ = ∑ _i ∈ S, (n.factorial : K) * ∏ j ∈ S, L {j} := by
          refine sum_congr rfl fun i hi => ?_
          rw [sdiff_singleton_eq_erase,ih _ (by rw [card_erase_of_mem hi,hc]; omega),
            mul_left_comm,mul_prod_erase S (fun j => L {j}) hi]
        _ = _ := by rw [sum_const,nsmul_eq_mul,hc,Nat.factorial_succ,Nat.cast_mul,_root_.mul_assoc]
    · intro t ht hn
      have hz : L t = 0 := by
        by_contra h
        exact hn (mem_powersetCard.mpr ⟨mem_powerset.mp ht,hp _ h⟩)
      simp [hz]

namespace Scale
variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K] (ω : K)

/-- The five-point substitution respects convolution powers, including degree zero. -/
theorem subst_pow (hw : ω^2 + ω + 1 = 0) (f : Finset α → K) (n : ℕ) :
    SA.pow (subst ω f) n = subst ω (SA.pow f n) := by
  induction n with
  | zero =>
    funext s
    rw [subst,sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp only [SA.pow,ite_true,one_mul]
      by_cases hs : s = ∅
      · simp [hs,ker,atom,fiber]
      · rw [ite_eq_right hs]
        exact Eq.symm (not_ne_iff.mp fun h =>
          hs (card_eq_zero.mp (by simpa using ((ker_ne_iff ω hw _ _).mp h).card)))
    · intro I _ hi
      simp [SA.pow,hi]
  | succ n ih =>
    rw [SA.pow,SA.pow,ih]
    exact funext (subst_prod ω hw _ _)

/-- All-ones linear form. -/
def ones (r : ℕ) : Finset (Fin r) → K := fun s => if s.card = 1 then 1 else 0

theorem onesPure (r : ℕ) : Pure 1 (ones (K := K) r) := by
  intro s h
  by_contra hn
  simp [ones,hn] at h

/-- Sum of disjoint copies of the square-zero quadratic. -/
def blocks (r : ℕ) := subst ω (ones r)

/-- Full top coefficient formula, with the factors taken on individual blocks. -/
theorem blocksTop (hw : ω^2 + ω + 1 = 0) (r : ℕ) (s : Finset (Fin r × Fin 5)) :
    SA.pow (blocks ω r) r s = (r.factorial : K) * ∏ i, q ω (fiber s i) := by
  rw [blocks,subst_pow ω hw,subst,sum_eq_single_of_mem univ (mem_univ _)]
  · rw [SA.linearCoeff _ (onesPure _) _ _ (by simp)]
    simp [ones,ker,atom]
  · intro I _ hi
    have hz : SA.pow (ones (K := K) r) r I = 0 := by
      by_contra h
      have hc : I.card = r := by simpa using SA.pure_pow (onesPure _) r I h
      exact hi (eq_univ_of_card I (by simpa using hc))
    rw [hz,zero_mul]

/-- The nonzero coefficients are precisely the edges inside individual blocks. -/
theorem blocksSupport (hw : ω^2 + ω + 1 = 0) (r : ℕ) (s : Finset (Fin r × Fin 5)) :
    blocks ω r s ≠ 0 ↔ ∃ i : Fin r, Pattern {i} s := by
  rw [blocks,subst_nonzero ω hw]
  constructor
  · rintro ⟨I,hI,hp⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp (onesPure _ _ hI)
    exact ⟨i,hp⟩
  · rintro ⟨i,hp⟩
    exact ⟨{i},by simp [ones],hp⟩

/-- On the i-th block, the form has exactly the original local coefficient. -/
theorem blocksEdge (hw : ω^2 + ω + 1 = 0) {r : ℕ} {s : Finset (Fin r × Fin 5)}
    {i : Fin r} (hp : Pattern {i} s) : blocks ω r s = q ω (fiber s i) := by
  rw [blocks,subst,sum_eq_single_of_mem {i} (mem_univ _)]
  · rw [show ones (K := K) r {i} = 1 from by simp [ones],one_mul,ker,
      prod_eq_single_of_mem i (mem_univ _)]
    · simp [atom]
    · intro j _ hji
      have he : fiber s j = ∅ := card_eq_zero.mp (by simpa [hji] using hp j)
      simp [atom,hji,he]
  · intro I _ hI
    have hz : ker ω I s = 0 := by
      by_contra hn
      exact hI (((ker_ne_iff ω hw I s).mp hn).unique hp)
    rw [hz,mul_zero]

/-- The construction works over any characteristic-zero field containing
a root of the third cyclotomic polynomial. -/
theorem blocksSharp [CharZero K] (hw : ω^2 + ω + 1 = 0) (r : ℕ) :
    Pure 2 (blocks ω r) ∧ SA.pow (blocks ω r) r ≠ 0 ∧ SA.pow (blocks ω r) (r+1) = 0 ∧
      (∀ S, Covers (blocks ω r) (blocks ω r) S → 4*r ≤ S.card) ∧
      ∃ S, Covers (blocks ω r) (blocks ω r) S ∧ S.card = 4*r := by
  refine ⟨subst_pure ω hw (onesPure r),?_,?_,?_,?_⟩
  · let t : Fin r → Finset (Fin 5) := fun _ => {0,1}
    apply Function.ne_iff.mpr
    refine ⟨assemble t,?_⟩
    rw [blocksTop ω hw,fiber_assemble,Pi.zero_apply]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (prod_ne_zero_iff.mpr fun i _ => (q_nonzero ω hw _).mpr
        (by change ({0,1} : Finset (Fin 5)).card = 2; decide))
  · have hz : SA.pow (ones (K := K) r) (r+1) = 0 := by
      funext I
      by_contra h
      have hc : I.card = r+1 := by simpa using SA.pure_pow (onesPure _) (r+1) I h
      have hl := card_le_univ I
      rw [Fintype.card_fin] at hl
      omega
    rw [blocks,subst_pow ω hw,hz]
    funext s
    simp [subst]
  · intro S hS
    have hc := covers_in ω hw hS
    have he : heavy S = univ := by
      apply eq_univ_of_forall
      intro i
      by_contra hn
      exact hc {i} (Or.inl (by simp [ones])) (disjoint_singleton_left.mpr hn)
    simpa [he] using cost S
  · have h : Covers (ones (K := K) r) (ones r) univ := by
      intro I hi hd
      obtain ⟨i,rfl⟩ := card_eq_one.mp (onesPure _ _ (hi.elim id id))
      exact disjoint_left.mp hd (mem_singleton_self _) (mem_univ _)
    obtain ⟨S,hS,he⟩ := covers_out ω hw h
    exact ⟨S,hS,by simpa using he⟩

end Scale

/-- Sharpness for every r in one fixed characteristic-zero field. -/
theorem quadSharp (r : ℕ) :
    ∃ q : Finset (Fin r × Fin 5) → AlgebraicClosure ℚ,
      Pure 2 q ∧ SA.pow q r ≠ 0 ∧ SA.pow q (r+1) = 0 ∧
      (∀ S, Covers q q S → 4*r ≤ S.card) ∧ ∃ S, Covers q q S ∧ S.card = 4*r := by
  obtain ⟨ω,hw⟩ := root_closure ℚ
  exact ⟨Scale.blocks ω r, Scale.blocksSharp ω hw r⟩

end Pouzet

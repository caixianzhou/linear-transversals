import Pouzet.ScaleFiber
import Pouzet.ScaleFive

/-! Termwise realization of the square-free algebra homomorphism.
    Variables are sent to quadratic forms on pairwise disjoint blocks. -/
open Finset
namespace Pouzet.Scale
variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K] (ω : K)

/-- Empty local monomial or the prescribed five-variable quadratic. -/
def atom (I : Finset α) (a : α) (u : Finset (Fin 5)) : K :=
  if a ∈ I then q ω u else if u = ∅ then 1 else 0

/-- The coefficient in the image of a fixed square-free monomial. -/
def ker (I : Finset α) (s : Finset (α × Fin 5)) : K :=
  ∏ a, atom ω I a (fiber s a)

/-- Extend the monomial replacement linearly. -/
def subst (f : Finset α → K) (s : Finset (α × Fin 5)) : K :=
  ∑ I, f I * ker ω I s

omit [Fintype α] in
theorem atom_prod (hw : ω^2 + ω + 1 = 0) (I J : Finset α) (a : α) (u : Finset (Fin 5)) :
    (∑ v ∈ u.powerset, atom ω I a v * atom ω J a (u \ v)) =
    if a ∈ I ∧ a ∈ J then 0 else atom ω (I ∪ J) a u := by
  by_cases hi : a ∈ I
  · by_cases hj : a ∈ J
    · simpa only [atom, hi, hj, ite_true, and_self] using q_square_zero ω hw u
    · rw [sum_eq_single_of_mem u (mem_powerset.mpr Subset.rfl)]
      · simp [atom,hi,hj]
      · intro v hv hne
        have hne' : u \ v ≠ ∅ := fun h => hne (Subset.antisymm (mem_powerset.mp hv)
          (sdiff_eq_empty_iff_subset.mp h))
        simp [atom,hj,hne']
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [atom,hi]
    · intro v _ hne
      simp [atom,hi,hne]

theorem ker_prod (hw : ω^2 + ω + 1 = 0) (I J : Finset α) (s : Finset (α × Fin 5)) :
    (∑ t ∈ s.powerset, ker ω I t * ker ω J (s \ t)) =
      if Disjoint I J then ker ω (I ∪ J) s else 0 := by
  unfold ker
  simp_rw [← prod_mul_distrib, fiber_sdiff]
  rw [power_factor s (fun a v => atom ω I a v * atom ω J a (fiber s a \ v))]
  simp_rw [atom_prod ω hw]
  by_cases h : Disjoint I J
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => ite_eq_right (fun hc => disjoint_left.mp h hc.1 hc.2)
  · rw [ite_eq_right h]
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp h
    exact prod_eq_zero (mem_univ a) (ite_eq_left ⟨ha,hb⟩)


private theorem disjoint_reindex (h : Finset α → Finset α → K) :
    (∑ I : Finset α, ∑ J : Finset α, if Disjoint I J then h I J else 0) =
      ∑ U : Finset α, ∑ I ∈ U.powerset, h I (U \ I) := by
  simp_rw [← sum_filter]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 ∪ x.2, x.1⟩)
      (fun y _ => ⟨y.2, y.1 \ y.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_sigma.mpr ⟨mem_univ _, mem_powerset.mpr subset_union_left⟩
  · intro y _
    exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, disjoint_sdiff⟩⟩
  · rintro ⟨I,J⟩ hx
    have hd : Disjoint I J := (mem_filter.mp (mem_sigma.mp hx).2).2
    have he : (I ∪ J) \ I = J := by
      ext a
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h, fun hi => disjoint_left.mp hd hi h⟩⟩
    simp [he]
  · rintro ⟨U,I⟩ hy
    have hs : I ⊆ U := mem_powerset.mp (mem_sigma.mp hy).2
    simp [union_sdiff_of_subset hs]
  · rintro ⟨I,J⟩ hx
    have hd : Disjoint I J := (mem_filter.mp (mem_sigma.mp hx).2).2
    have he : (I ∪ J) \ I = J := by
      ext a
      simp only [mem_sdiff, mem_union]
      exact ⟨fun h => h.1.resolve_left h.2,
        fun h => ⟨Or.inr h, fun hi => disjoint_left.mp hd hi h⟩⟩
    simp [he]

theorem subst_prod (hw : ω^2 + ω + 1 = 0) (f g : Finset α → K) (s : Finset (α × Fin 5)) :
    (∑ t ∈ s.powerset, subst ω f t * subst ω g (s \ t)) =
    subst ω (fun U => ∑ I ∈ U.powerset, f I * g (U \ I)) s := by
  calc
    _ = ∑ I : Finset α, ∑ J : Finset α, f I * g J *
          (∑ t ∈ s.powerset, ker ω I t * ker ω J (s \ t)) := by
      simp only [subst, sum_mul, mul_sum]
      conv_rhs => rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun I _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun J _ => sum_congr rfl fun t _ => by ring
    _ = ∑ I : Finset α, ∑ J : Finset α, if Disjoint I J then
          f I * g J * ker ω (I ∪ J) s else 0 := by
      refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
      rw [ker_prod ω hw]; split <;> simp
    _ = _ := by
      rw [disjoint_reindex (fun I J => f I * g J * ker ω (I ∪ J) s)]
      refine sum_congr rfl fun U _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun I hI => by rw [union_sdiff_of_subset (mem_powerset.mp hI)]

theorem subst_zero (hw : ω^2 + ω + 1 = 0) {f g : Finset α → K} (h : ZeroProd f g) :
    ZeroProd (subst ω f) (subst ω g) := by
  intro s
  rw [subst_prod ω hw]
  unfold ZeroProd at h
  simp [subst,h]

end Pouzet.Scale

import Pouzet.SAdefs
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Multiplication in the set algebra
All sums are over subsets of a fixed finite set, even if the ambient type is infinite.
Associativity reindexes a sum over chains by ordered partitions into three pieces.
-/
open Finset
namespace Pouzet.SA
variable {α K : Type*} [DecidableEq α] [Field K]

private theorem twice_complement {u s : Finset α} (h : u ⊆ s) : s \ (s \ u) = u := by
  have e : (s \ u ∪ u) \ (s \ u) = u :=
    union_sdiff_cancel_left disjoint_sdiff.symm
  rwa [sdiff_union_of_subset h] at e

theorem mul_comm (f g : Finset α → K) : mul f g = mul g f := by
  funext s
  unfold mul
  refine sum_bij' (fun u _ => s \ u) (fun v _ => s \ v) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ _ => mem_powerset.mpr sdiff_subset
  · exact fun _ hu => twice_complement (mem_powerset.mp hu)
  · exact fun _ hv => twice_complement (mem_powerset.mp hv)
  · intro u hu
    rw [twice_complement (mem_powerset.mp hu), _root_.mul_comm]

theorem mul_assoc (f g h : Finset α → K) : mul (mul f g) h = mul f (mul g h) := by
  funext s
  simp only [mul, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1 \ x.2⟩)
      (fun y _ => ⟨y.1 ∪ y.2,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T,u⟩ hx
    obtain ⟨hT,hu⟩ := mem_sigma.mp hx
    have ht : T ⊆ s := mem_powerset.mp hT
    have hi : u ⊆ T := mem_powerset.mp hu
    refine mem_sigma.mpr ⟨mem_powerset.mpr (hi.trans ht),mem_powerset.mpr ?_⟩
    intro i h
    exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  · rintro ⟨u,v⟩ hy
    obtain ⟨hu,hv⟩ := mem_sigma.mp hy
    have hi : u ⊆ s := mem_powerset.mp hu
    have hj : v ⊆ s \ u := mem_powerset.mp hv
    exact mem_sigma.mpr ⟨mem_powerset.mpr (union_subset hi (hj.trans sdiff_subset)),
      mem_powerset.mpr subset_union_left⟩
  · rintro ⟨T,u⟩ hx
    have hi : u ⊆ T := mem_powerset.mp (mem_sigma.mp hx).2
    simp [union_sdiff_of_subset hi]
  · rintro ⟨u,v⟩ hy
    have hj : v ⊆ s \ u := mem_powerset.mp (mem_sigma.mp hy).2
    have hd : Disjoint u v := Disjoint.mono_right hj disjoint_sdiff
    simp [union_sdiff_cancel_left hd]
  · rintro ⟨T,u⟩ hx
    obtain ⟨hT,hu⟩ := mem_sigma.mp hx
    have ht : T ⊆ s := mem_powerset.mp hT
    have hi : u ⊆ T := mem_powerset.mp hu
    have he : (s \ u) \ (T \ u) = s \ T := by
      have hd : Disjoint (T \ u) (s \ T) := Disjoint.mono_left sdiff_subset disjoint_sdiff
      have e := union_sdiff_cancel_left hd
      rwa [union_comm, sdiff_union_sdiff_cancel ht hi] at e
    simp only [he,_root_.mul_assoc]

theorem zero_mul (f : Finset α → K) : mul 0 f = 0 := by
  funext s
  simp [mul]

theorem mul_zero (f : Finset α → K) : mul f 0 = 0 := by rw [mul_comm,zero_mul]

theorem pow_zero_mul (f g : Finset α → K) : mul (pow f 0) g = g := by
  funext s
  unfold mul
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [pow]
  · intro t _ ht
    simp [pow,ht]

theorem pow_one (f : Finset α → K) : pow f 1 = f := by
  change mul f (pow f 0) = _
  rw [mul_comm,pow_zero_mul]

theorem pow_add (f : Finset α → K) (m n : ℕ) :
    pow f (m+n) = mul (pow f m) (pow f n) := by
  induction m with
  | zero => rw [Nat.zero_add,pow_zero_mul]
  | succ m ih => rw [Nat.succ_add,pow,pow,ih,mul_assoc]

theorem clip_mul (Y : Finset α) (f g : Finset α → K) :
    clip Y (mul f g) = mul (clip Y f) (clip Y g) := by
  funext s
  unfold clip mul
  by_cases hd : Disjoint s Y
  · rw [ite_eq_left hd]
    refine sum_congr rfl fun t ht => ?_
    have h1 := Disjoint.mono_left (mem_powerset.mp ht) hd
    have h2 : Disjoint (s \ t) Y := Disjoint.mono_left sdiff_subset hd
    simp only [h1,h2,ite_true]
  · rw [ite_eq_right hd]
    symm
    refine sum_eq_zero fun t ht => ?_
    by_cases h1 : Disjoint t Y
    · have h2 : ¬ Disjoint (s \ t) Y := by
        intro hh
        apply hd
        have he := disjoint_union_left.mpr ⟨h1,hh⟩
        rwa [union_sdiff_of_subset (mem_powerset.mp ht)] at he
      simp [h2]
    · simp [h1]

theorem clip_pow (Y : Finset α) (f : Finset α → K) (n : ℕ) :
    clip Y (pow f n) = pow (clip Y f) n := by
  induction n with
  | zero =>
    funext s
    by_cases he : s = ∅ <;> simp [pow,clip,he]
  | succ n ih => rw [pow,pow,clip_mul,ih]

theorem pure_mul {f g : Finset α → K} {m n : ℕ} (hf : Pure m f) (hg : Pure n g) :
    Pure (m+n) (mul f g) := by
  intro s hs
  obtain ⟨t,ht,hn⟩ := exists_ne_zero_of_sum_ne_zero hs
  have hc := card_sdiff_add_card_eq_card (mem_powerset.mp ht)
  rw [hg _ (right_ne_zero_of_mul hn),hf _ (left_ne_zero_of_mul hn),add_comm] at hc
  exact hc.symm

theorem pure_pow {f : Finset α → K} {m : ℕ} (hf : Pure m f) (r : ℕ) :
    Pure (m*r) (pow f r) := by
  induction r with
  | zero =>
    intro s hs
    by_cases he : s = ∅
    · simp [he]
    · simp [pow,he] at hs
  | succ r ih =>
    rw [pow,Nat.mul_succ,add_comm]
    exact pure_mul hf ih

theorem pure_deriv {f : Finset α → K} {m : ℕ} (hf : Pure m f) (J : Finset α) :
    Pure (m-J.card) (deriv J f) := by
  intro s hs
  unfold deriv at hs
  split at hs
  next hd =>
    have hc := hf _ hs
    rw [card_union_of_disjoint hd.symm] at hc
    omega
  next => exact False.elim (hs rfl)

theorem mul_sum {β : Type*} (f : Finset α → K) (s : Finset β) (g : β → Finset α → K) :
    mul f (∑ i ∈ s, g i) = ∑ i ∈ s, mul f (g i) := by
  funext t
  simp only [mul, Finset.sum_apply, Finset.mul_sum]
  rw [sum_comm]

end Pouzet.SA

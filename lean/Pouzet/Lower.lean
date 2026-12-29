import Pouzet.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# The general lower construction

The block construction follows Pouzet, RAIRO 42 (2008), Lemma 4.1.
On the n-subsets of each block use the explicit rational weights
(-1)^r r! (n-r)!, where r counts points in its first half.
-/

open Finset
namespace Pouzet
namespace Lower

abbrev Point (m n : ℕ) := Fin m × Fin n × Bool

variable {m n : ℕ}

def row (i : Fin m) : Finset (Point m n) := {i} ×ˢ univ

@[simp] theorem mem_row {x : Point m n} {i : Fin m} : x ∈ row i ↔ x.1 = i := by
  simp only [row, mem_product, mem_singleton, mem_univ, and_true]

@[simp] theorem card_row (i : Fin m) : (row (n := n) i).card = n * 2 := by
  simp [row, Fintype.card_prod]

def red (x : Point m n) : Prop := x.2.2 = true
instance (x : Point m n) : Decidable (red x) := inferInstanceAs (Decidable (x.2.2 = true))

def w (r b : ℕ) : ℚ := (-1 : ℚ) ^ r * r.factorial * b.factorial

theorem w_ne (r b : ℕ) : w r b ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))

theorem w_cancel (r b : ℕ) :
    (r + 1) • w r (b + 1) + (b + 1) • w (r + 1) b = 0 := by
  simp only [w, nsmul_eq_mul, Nat.factorial_succ, pow_succ, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul]
  ring

def weight (s : Finset (Point m n)) : ℚ :=
  w (s.filter red).card (s.filter (fun x => ¬ red x)).card

theorem sum_weight (i : Fin m) (s : Finset (Point m n)) (hs : s ⊆ row i)
    (hcard : s.card = n + 1) : ∑ x ∈ s, weight (s.erase x) = 0 := by
  have hr : (s.filter red).card ≤ n := by
    have sub : s.filter red ⊆ ({i} ×ˢ (univ ×ˢ {true})) := by
      intro x hx
      obtain ⟨ha, hb⟩ := mem_filter.mp hx
      simp only [mem_product, mem_singleton, mem_univ, and_self, mem_row.mp (hs ha), show x.2.2 = true from hb]
    simpa using card_le_card sub
  have hb : (s.filter (fun x => ¬red x)).card ≤ n := by
    have sub : s.filter (fun x => ¬red x) ⊆ ({i} ×ˢ (univ ×ˢ {false})) := by
      intro x hx
      obtain ⟨ha, hb⟩ := mem_filter.mp hx
      simp only [mem_product, mem_singleton, mem_univ, and_self, mem_row.mp (hs ha), show x.2.2 = false by simpa [red] using hb]
    simpa using card_le_card sub
  have hadd := card_filter_add_card_filter_not (s := s) red
  let r := (s.filter red).card - 1
  let b := (s.filter (fun x => ¬red x)).card - 1
  have hr' : (s.filter red).card = r + 1 := by unfold r; omega
  have hb' : (s.filter (fun x => ¬red x)).card = b + 1 := by unfold b; omega
  have rside : (∑ x ∈ s.filter red, weight (s.erase x)) =
      ∑ _x ∈ s.filter red, w r (b+1) := by
    refine sum_congr rfl ?_
    intro x hx
    have hnot : x ∉ s.filter (fun y => ¬red y) := by simp [(mem_filter.mp hx).2]
    unfold weight
    rw [filter_erase, filter_erase, card_erase_of_mem hx, erase_eq_of_notMem hnot, hb']
  have bside : (∑ x ∈ s.filter (fun x => ¬red x), weight (s.erase x)) =
      ∑ _x ∈ s.filter (fun x => ¬red x), w (r+1) b := by
    refine sum_congr rfl ?_
    intro x hx
    have hnot : x ∉ s.filter red := by simp [(mem_filter.mp hx).2]
    unfold weight
    rw [filter_erase, filter_erase, card_erase_of_mem hx, erase_eq_of_notMem hnot, hr']
  rw [← sum_filter_add_sum_filter_not s red, rside, bside, sum_const, sum_const, hr', hb']
  exact w_cancel r b


/-- A single point from each block is chosen in the support of f. -/
def f (s : Finset (Point m n)) : ℚ :=
  if ∀ i : Fin m, (s.filter fun x => x.1 = i).card = 1 then 1 else 0

def localG (i : Fin m) (s : Finset (Point m n)) : ℚ :=
  if s.card = n ∧ s ⊆ row i then weight s else 0

def g (s : Finset (Point m n)) : ℚ := ∑ i : Fin m, localG i s

theorem f_ne (s : Finset (Point m n)) :
    f s ≠ 0 ↔ ∀ i : Fin m, (s.filter fun x => x.1 = i).card = 1 := by
  simp [f]

theorem g_row (hn : 0 < n) {s : Finset (Point m n)} {i : Fin m} (hs : s ⊆ row i)
    (hc : s.card = n) : g s ≠ 0 := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < s.card by omega)
  unfold g
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · unfold localG
    rw [ite_eq_left ⟨hc,hs⟩]
    exact w_ne _ _
  intro j _ hj
  have hnot : ¬ s ⊆ row j := by
    intro h
    exact hj ((mem_row.mp (h hx)).symm.trans (mem_row.mp (hs hx)))
  simp [localG, hnot]

theorem pure_f : Pure m (f (m := m) (n := n)) := by
  intro s hs
  have he := sum_card_fiberwise_eq_card_filter s (univ : Finset (Fin m)) Prod.fst
  simpa [(f_ne s).mp hs] using he.symm

theorem pure_g : Pure n (g (m := m) (n := n)) := by
  intro s hs
  by_contra h
  exact hs (by simp [g, localG, h])

theorem section_f (x : Fin m → Point m n) (hx : ∀ i, (x i).1 = i) :
    f (univ.image x) ≠ 0 := by
  apply (f_ne _).mpr
  intro i
  apply card_eq_one.mpr
  refine ⟨x i, ?_⟩
  ext y
  rw [mem_filter, mem_singleton, mem_image]
  constructor
  · rintro ⟨⟨j, _, rfl⟩, h⟩
    rw [hx] at h
    rw [h]
  · rintro rfl
    exact ⟨⟨i, mem_univ _, rfl⟩, hx i⟩

theorem f_nonzero (hn : 0 < n) : f (m := m) (n := n) ≠ 0 := by
  intro h
  apply section_f (fun i : Fin m => (i, ⟨0, hn⟩, true) : Fin m → Point m n) (fun _ => rfl)
  rw [h]
  rfl

theorem g_nonzero (hm : 0 < m) (hn : 0 < n) : g (m := m) (n := n) ≠ 0 := by
  let i : Fin m := ⟨0,hm⟩
  have enough : n ≤ (row (n:=n) i).card := by rw [card_row]; omega
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq enough
  intro h
  apply g_row hn hs hc
  rw [h]
  rfl


theorem row_full {s : Finset (Point m n)} (h : Covers f g s) :
    ∃ i : Fin m, (row i) ⊆ s := by
  by_contra! hn
  have hex : ∀ i : Fin m, ∃ x : Point m n, x ∈ row i ∧ x ∉ s :=
    fun i => not_subset.mp (hn i)
  choose x hx ho using hex
  apply h (univ.image x) (Or.inl (section_f x (fun i => mem_row.mp (hx i))))
  apply disjoint_left.mpr
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact ho i

theorem row_many (hn : 0 < n) {s : Finset (Point m n)} (h : Covers f g s) (i : Fin m) :
    n + 1 ≤ (row i ∩ s).card := by
  have he : (row i \ s).card < n := by
    by_contra! hle
    obtain ⟨t, hsub, hc⟩ := exists_subset_card_eq hle
    have hr : t ⊆ row i := fun _ hx => (mem_sdiff.mp (hsub hx)).1
    apply h t (Or.inr (g_row hn hr hc))
    exact disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hsub hx)).2)
  have hc := card_sdiff_add_card_inter (row i) s
  rw [card_row] at hc
  omega

theorem size_cover (hm : 0 < m) (hn : 0 < n) {s : Finset (Point m n)}
    (h : Covers f g s) : (m+1)*(n+1)-2 ≤ s.card := by
  obtain ⟨i, hi⟩ := row_full h
  have he : ∑ j : Fin m, (row j ∩ s).card = s.card := by
    have eq (j : Fin m) : row j ∩ s = s.filter (fun x => x.1 = j) := by
      ext x
      simp [and_comm]
    simpa [eq] using (show (∑ j : Fin m, (s.filter (fun x => x.1 = j)).card) =
        s.card from by simpa using sum_card_fiberwise_eq_card_filter s (univ : Finset (Fin m)) Prod.fst)
  have ge : ∑ _j ∈ univ.erase i, (n+1) ≤ ∑ j ∈ univ.erase i, (row j ∩ s).card := by
    exact sum_le_sum (fun j _ => row_many hn h j)
  have hcard : (row i ∩ s).card = n*2 := by
    rw [inter_eq_left.mpr hi, card_row]
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin] at ge
  rw [← add_sum_erase _ _ (mem_univ i), hcard] at he
  have hv : (m+1)*(n+1)-2 = n*2 + (m-1)*(n+1) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hm', Nat.succ_sub_one, Nat.succ_eq_add_one]
    apply Nat.sub_eq_of_eq_add
    ring
  rw [hv, ← he]
  exact Nat.add_le_add_left ge _


/-- After fixing the row of g, every surviving term is obtained by
selecting one point of that row in the argument of f. -/
private theorem surviving {s t : Finset (Point m n)} {i : Fin m} (ht : t ⊆ s)
    (hf : f t ≠ 0) (hg : localG i (s \ t) ≠ 0) :
    t ∈ (s ∩ row i).image (fun x => insert x (s \ row i)) := by
  have sub : s \ t ⊆ row i := by
    by_contra hh
    exact hg (by simp [localG, hh])
  obtain ⟨x, hx⟩ := card_eq_one.mp ((f_ne _).mp hf i)
  have hix := mem_filter.mp (show x ∈ t.filter (fun y => y.1 = i) by simp [hx])
  refine mem_image.mpr ⟨x, mem_inter.mpr ⟨ht hix.1, mem_row.mpr hix.2⟩, ?_⟩
  ext y
  rw [mem_insert, mem_sdiff, mem_row]
  constructor
  · rintro (rfl | ⟨hys,hyi⟩)
    · exact hix.1
    by_contra hyt
    exact hyi (mem_row.mp (sub (mem_sdiff.mpr ⟨hys,hyt⟩)))
  intro hyt
  by_cases hyi : y.1 = i
  · left
    apply mem_singleton.mp
    rw [← hx]
    exact mem_filter.mpr ⟨hyt,hyi⟩
  · exact Or.inr ⟨ht hyt,hyi⟩

private theorem comp_eq {s : Finset (Point m n)} {i : Fin m} {x : Point m n}
    (_hx : x ∈ s ∩ row i) :
    s \ insert x (s \ row i) = (s ∩ row i).erase x := by
  ext y
  simp only [mem_sdiff, mem_insert, mem_erase, mem_inter]
  tauto

private theorem f_insert {s : Finset (Point m n)} {i : Fin m} {x : Point m n}
    (hx : x ∈ row i) :
    f (insert x (s \ row i)) =
      if ∀ j : Fin m, j ≠ i → ((s \ row i).filter fun y => y.1 = j).card = 1
      then 1 else 0 := by
  have he : ((s \ row i).filter fun y => y.1 = i) = ∅ := by
    ext y
    simp
  unfold f
  apply if_congr _ rfl rfl
  constructor
  · intro h j hj
    simpa [filter_insert, mem_row.mp hx, Ne.symm hj] using h j
  · intro h j
    by_cases hj : j = i
    · subst j
      simp [filter_insert, mem_row.mp hx, he]
    simpa [filter_insert, mem_row.mp hx, Ne.symm hj] using h j hj

private theorem localG_erase {s : Finset (Point m n)} {i : Fin m} {x : Point m n}
    (hx : x ∈ s ∩ row i) :
    localG i ((s ∩ row i).erase x) =
      if (s ∩ row i).card = n+1 then weight ((s ∩ row i).erase x) else 0 := by
  have hc := card_pos.mpr (show (s ∩ row i).Nonempty from ⟨x,hx⟩)
  have hs : (s ∩ row i).erase x ⊆ row i :=
    (erase_subset x _).trans inter_subset_right
  unfold localG
  apply if_congr _ rfl rfl
  rw [card_erase_of_mem hx, and_iff_left hs]
  omega


theorem product_local (s : Finset (Point m n)) (i : Fin m) :
    ∑ t ∈ s.powerset, f t * localG i (s \ t) = 0 := by
  let R := s ∩ row i
  let Q := s \ row i
  have sub : R.image (fun x => insert x Q) ⊆ s.powerset := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    apply mem_powerset.mpr
    intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact (mem_inter.mp hx).1
    · exact (mem_sdiff.mp h).1
  have inj : Set.InjOn (fun x => insert x Q) (↑R : Set (Point m n)) := by
    intro x hx y _ he
    change insert x Q = insert y Q at he
    have hm : x ∈ insert y Q := by rw [← he]; exact mem_insert_self x Q
    rcases mem_insert.mp hm with heq | h
    · exact heq
    · exact False.elim ((mem_sdiff.mp h).2 (mem_inter.mp hx).2)
  rw [← sum_subset sub, sum_image inj]
  · let c : ℚ :=
      if ∀ j : Fin m, j ≠ i → (Q.filter fun y => y.1 = j).card = 1 then 1 else 0
    have he (x : Point m n) (hx : x ∈ R) :
        f (insert x Q) * localG i (s \ insert x Q) =
          c * (if R.card = n+1 then weight (R.erase x) else 0) := by
      unfold R Q c
      rw [comp_eq hx, f_insert (mem_inter.mp hx).2, localG_erase hx]
    rw [sum_congr rfl he, ← mul_sum, sum_ite_irrel]
    split
    · rename_i h
      rw [sum_weight i R inter_subset_right h, mul_zero]
    · simp
  · intro t ht hnot
    by_cases hf : f t = 0
    · simp [hf]
    by_cases hg : localG i (s \ t) = 0
    · simp [hg]
    exact False.elim (hnot (surviving (mem_powerset.mp ht) hf hg))

theorem product_zero : ZeroProd (f (m := m) (n := n)) g := by
  intro s
  simp only [g, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => product_local s i

/-- The lower construction attains its claimed cover size exactly. -/
theorem attain (hm : 0 < m) (hn : 0 < n) :
    ∃ s : Finset (Point m n), Covers f g s ∧ s.card = (m+1)*(n+1)-2 := by
  let i : Fin m := ⟨0, hm⟩
  have chooseRow : ∀ j : Fin m, ∃ T ⊆ row (n := n) j, T.card = n+1 := by
    intro j
    apply exists_subset_card_eq
    rw [card_row]
    omega
  choose T hT hc using chooseRow
  let s := row (n := n) i ∪ (univ.erase i).biUnion T
  have R : row i ⊆ s := subset_union_left
  have ht (j : Fin m) : T j ⊆ s := by
    by_cases h : j = i
    · subst j
      exact (hT i).trans R
    exact (subset_biUnion_of_mem T (mem_erase.mpr ⟨h,mem_univ j⟩)).trans subset_union_right
  have cover : Covers f g s := by
    intro t hh hd
    rcases hh with hf | hg
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (t.filter fun y => y.1 = i).card by
        rw [(f_ne t).mp hf i]; decide)
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact disjoint_left.mp hd ha (R (mem_row.mpr hb))
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hg
    have prop : t.card = n ∧ t ⊆ row j := by
      by_contra he
      exact hj (by simp [localG, he])
    have sub : t ⊆ row j \ T j := fun _ hx =>
      mem_sdiff.mpr ⟨prop.2 hx,fun h => disjoint_left.mp hd hx (ht j h)⟩
    have := card_le_card sub
    rw [prop.1, card_sdiff_of_subset (hT j), hc, card_row] at this
    omega
  refine ⟨s, cover, le_antisymm ?_ (size_cover hm hn cover)⟩
  have hu : s.card ≤ (row (n:=n) i).card + ∑ j ∈ univ.erase i, (T j).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
  simp only [card_row,hc,sum_const,nsmul_eq_mul,Nat.cast_id,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin] at hu
  refine hu.trans (le_of_eq ?_)
  symm
  obtain ⟨m',hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [hm',Nat.succ_sub_one,Nat.succ_eq_add_one]
  apply Nat.sub_eq_of_eq_add
  ring

end Lower

/-- Pouzet's lower bound with a concrete rational instance on 2mn vertices. -/
theorem pouzetLower (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ f g : Finset (Fin m × (Fin n × Bool)) → ℚ,
      Pure m f ∧ Pure n g ∧ f ≠ 0 ∧ g ≠ 0 ∧ ZeroProd f g ∧
      ∀ S, Covers f g S → (m+1)*(n+1)-2 ≤ S.card :=
  ⟨Lower.f, Lower.g, Lower.pure_f, Lower.pure_g, Lower.f_nonzero hn, Lower.g_nonzero hm hn,
    Lower.product_zero, fun _ => Lower.size_cover hm hn⟩

end Pouzet

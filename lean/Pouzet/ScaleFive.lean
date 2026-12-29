import Pouzet.Basic
import Mathlib.Data.Fintype.Powerset

/-! A full-support, square-zero quadratic on five vertices. -/
open Finset
namespace Pouzet.Scale

/-- The three opposite-edge matchings on the noncentral vertices have
weights 1, ω, ω², respectively. All four edges from 0 have weight 1. -/
def color (t : Finset (Fin 5)) : ℕ :=
  if t = {1,3} ∨ t = {2,4} then 1
  else if t = {1,4} ∨ t = {2,3} then 2 else 0

variable {K : Type*} [Field K] (ω : K)

def q (t : Finset (Fin 5)) : K := if t.card = 2 then ω ^ color t else 0

theorem q_nonzero (hw : ω ^ 2 + ω + 1 = 0) (t : Finset (Fin 5)) :
    q ω t ≠ 0 ↔ t.card = 2 := by
  have hn : ω ≠ 0 := by
    intro h
    rw [h] at hw
    simp at hw
  unfold q
  split
  · exact iff_of_true (pow_ne_zero _ hn) ‹_›
  · simp_all

private def pieces (s : Finset (Fin 5)) (j : ℕ) : Finset (Finset (Fin 5)) :=
  s.powerset.filter fun t => t.card = 2 ∧ (s \ t).card = 2 ∧
    (color t + color (s \ t)) % 3 = j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem counts : ∀ s : Finset (Fin 5), (pieces s 0).card = (pieces s 1).card ∧
    (pieces s 1).card = (pieces s 2).card := by
  decide +kernel

private theorem cyc (hw : ω^2 + ω + 1 = 0) (n : ℕ) : ω ^ n = ω ^ (n % 3) := by
  have h3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω^2 + ω + 1) * (ω - 1) + 1 := by ring
         _ = 1 := by rw [hw, zero_mul, zero_add]
  calc
    ω ^ n = ω ^ (n%3 + 3*(n/3)) := congrArg (ω ^ ·) (Nat.mod_add_div n 3).symm
    _ = ω ^ (n%3) := by rw [pow_add, pow_mul, h3, one_pow, mul_one]

private theorem qterm (hw : ω^2 + ω + 1 = 0) (s t : Finset (Fin 5)) :
    q ω t * q ω (s \ t) =
      (if t.card = 2 ∧ (s \ t).card = 2 ∧ (color t + color (s \ t)) % 3 = 0 then 1 else 0) +
      (if t.card = 2 ∧ (s \ t).card = 2 ∧ (color t + color (s \ t)) % 3 = 1 then ω else 0) +
      (if t.card = 2 ∧ (s \ t).card = 2 ∧ (color t + color (s \ t)) % 3 = 2 then ω^2 else 0) := by
  by_cases ht : t.card = 2
  · by_cases hu : (s \ t).card = 2
    · rw [q, q, ite_eq_left ht, ite_eq_left hu, ← pow_add, cyc ω hw]
      have he : (color t + color (s \ t)) % 3 = 0 ∨ (color t + color (s \ t)) % 3 = 1 ∨
          (color t + color (s \ t)) % 3 = 2 := by omega
      rcases he with h | h | h <;> simp [ht,hu,h]
    · simp [q,hu]
  · simp [q,ht]

theorem q_square_zero (hw : ω^2 + ω + 1 = 0) : ZeroProd (q ω) (q ω) := by
  intro s
  simp_rw [qterm ω hw s]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
      sum_const, sum_const, sum_const]
  change (pieces s 0).card • (1 : K) + (pieces s 1).card • ω + (pieces s 2).card • (ω^2) = 0
  rw [(counts s).1, (counts s).2, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← mul_add, ← mul_add,
    show 1 + ω + ω^2 = 0 from by rw [add_comm 1, add_comm _ (ω^2), ← add_assoc, hw], mul_zero]

end Pouzet.Scale

import Pouzet.Lower
import Transversal.QuadPair
import Mathlib.Analysis.Asymptotics.Basic

/-! The least uniform parameter is defined directly from the linear bound. -/
open Finset Filter Asymptotics
namespace Pouzet

def UniformBound (m n c : ℕ) : Prop :=
  ∀ (α K : Type) [DecidableEq α] [Field K] [CharZero K],
    (∃ s : Finset α, m+n ≤ s.card) →
    ∀ f g : Finset α → K, Pure m f → Pure n g → f ≠ 0 → g ≠ 0 → ZeroProd f g →
      ∃ S, S.card ≤ c ∧ Covers f g S

theorem uniformLinear (m n : ℕ) : UniformBound m n (SA.jointFactor m * n) := by
  intro α K _ _ _ _ f g hf hg hnf hng hz
  exact SA.fixedDegree m n f g hf hg hnf hng hz

theorem uniformExists (m n : ℕ) : ∃ c, UniformBound m n c :=
  ⟨_, uniformLinear m n⟩

noncomputable def tauNat (m n : ℕ) : ℕ := by
  classical
  exact Nat.find (uniformExists m n)

theorem leastNat (m n : ℕ) : IsLeast {c | UniformBound m n c} (tauNat m n) := by
  classical
  exact ⟨Nat.find_spec (uniformExists m n), fun _ h => Nat.find_min' (uniformExists m n) h⟩

theorem tauSymm (m n : ℕ) : tauNat m n = tauNat n m := by
  have step (d e : ℕ) : tauNat d e ≤ tauNat e d := by
    apply (leastNat d e).2
    intro α K _ _ _ hsize f g hf hg nf ng hz
    have hz' : ZeroProd g f := by
      have h0 : SA.mul g f = 0 := (SA.mul_comm g f).trans (funext hz)
      exact fun S => congrFun h0 S
    have hu : UniformBound e d (tauNat e d) := (leastNat e d).1
    rw [Nat.add_comm d e] at hsize
    obtain ⟨S,hS,hs⟩ := hu α K hsize g f hg hf ng nf hz'
    exact ⟨S,hS,fun I hI => hs I hI.symm⟩
  exact le_antisymm (step m n) (step n m)

theorem linearGeneral (m n : ℕ) : tauNat m n ≤ SA.jointFactor m * n :=
  (leastNat m n).2 (uniformLinear m n)

theorem linearQuadratic (n : ℕ) : tauNat 2 n ≤ 6*n+1 := by
  apply (leastNat 2 n).2
  intro α K _ _ _ _ f g hf hg hnf hng hz
  exact SA.sixBound f g hf hg hnf hng hz

theorem linearOrder (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (m+1)*(n+1)-2 ≤ tauNat m n ∧ tauNat m n ≤ SA.jointFactor m * n := by
  refine ⟨?_,linearGeneral m n⟩
  obtain ⟨f,g,hf,hg,hnf,hng,hz,hc⟩ := pouzetLower m n hm hn
  have hsize : ∃ s : Finset (Fin m × (Fin n × Bool)), m+n ≤ s.card := by
    refine ⟨univ, ?_⟩
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have h₁ := Nat.mul_le_mul_left m hn
    have h₂ := Nat.mul_le_mul_right n hm
    rw [← Nat.mul_assoc]
    nlinarith
  have hu : UniformBound m n (tauNat m n) := (leastNat m n).1
  obtain ⟨S,hs,hcover⟩ := hu _ ℚ hsize f g hf hg hnf hng hz
  exact (hc S hcover).trans hs

theorem factors :
    SA.jointFactor 1 = 2 ∧ SA.jointFactor 2 = 14 ∧
      SA.jointFactor 3 = 74 ∧ SA.jointFactor 4 = 402 := by decide

theorem degreeOne (n : ℕ) (hn : 0 < n) : tauNat 1 n = 2*n := by
  obtain ⟨a,b⟩ := linearOrder 1 n (by decide) hn
  rw [factors.1] at b
  omega

theorem atLeastTwice (m n : ℕ) (hm : 0 < m) : 2*n ≤ tauNat m n := by
  by_cases h0 : 0 < n
  · apply le_trans _ (linearOrder m n hm h0).1
    have := Nat.mul_le_mul_right (n+1) (show 2 ≤ m+1 by omega)
    omega
  · omega

/-- Big theta in the standard real-valued sense, along the natural numbers. -/
theorem linearTheta (m : ℕ) (hm : 0 < m) :
    (fun n : ℕ => (tauNat m n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  constructor
  · apply isBigO_of_le' (c := (SA.jointFactor m : ℝ)) atTop
    intro n
    simp only [Real.norm_natCast]
    exact_mod_cast linearGeneral m n
  · apply isBigO_of_le atTop
    intro n
    simp only [Real.norm_natCast]
    have h : n ≤ tauNat m n := le_trans (by omega) (atLeastTwice m n hm)
    exact_mod_cast h

end Pouzet

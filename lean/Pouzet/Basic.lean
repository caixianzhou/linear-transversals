import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Pouzet

variable {α K : Type*} [Field K]

def Pure (m : ℕ) (f : Finset α → K) : Prop := ∀ s, f s ≠ 0 → s.card = m
def ZeroProd [DecidableEq α] (f g : Finset α → K) : Prop :=
  ∀ s, ∑ t ∈ s.powerset, f t * g (s \ t) = 0
def Covers (f g : Finset α → K) (S : Finset α) : Prop :=
  ∀ t, f t ≠ 0 ∨ g t ≠ 0 → ¬ Disjoint t S

end Pouzet

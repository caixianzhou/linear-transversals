import Pouzet.Basic

/-! Coefficients, restriction and links for the uniform finiteness argument. -/
open Finset
namespace Pouzet.SA
variable {α K : Type*} [DecidableEq α] [Field K]

def mul (f g : Finset α → K) (s : Finset α) : K := ∑ t ∈ s.powerset, f t * g (s \ t)

def pow (f : Finset α → K) : ℕ → Finset α → K
  | 0 => fun s => if s = ∅ then 1 else 0
  | n+1 => mul f (pow f n)

def clip (Y : Finset α) (f : Finset α → K) (s : Finset α) :=
  if Disjoint s Y then f s else 0

def deriv (J : Finset α) (f : Finset α → K) (s : Finset α) :=
  if Disjoint s J then f (J ∪ s) else 0

end Pouzet.SA

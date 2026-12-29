import Pouzet.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Independent blocks of a finite product set and a Fubini formula over their subsets. -/

open Finset
namespace Pouzet.Scale
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Select the second coordinates belonging to a block. -/
def fiber (s : Finset (α × β)) (i : α) : Finset β :=
  univ.filter fun b => (i,b) ∈ s

/-- Assemble subsets of disjoint blocks. -/
def assemble (t : α → Finset β) : Finset (α × β) :=
  univ.biUnion fun a => (t a).image fun b => (a,b)

omit [Fintype α] in
@[simp] theorem mem_fiber {s : Finset (α × β)} {a : α} {b : β} :
    b ∈ fiber s a ↔ (a,b) ∈ s := by simp [fiber]

omit [Fintype β] in
@[simp] theorem mem_assemble {t : α → Finset β} {a : α} {b : β} :
    (a,b) ∈ assemble t ↔ b ∈ t a := by simp [assemble]

@[simp] theorem assemble_fiber (s : Finset (α × β)) : assemble (fiber s) = s := by
  ext ⟨a,b⟩
  simp

@[simp] theorem fiber_assemble (t : α → Finset β) : fiber (assemble t) = t := by
  funext i
  ext b
  simp

omit [Fintype α] in
@[simp] theorem fiber_sdiff (s t : Finset (α × β)) (a : α) :
    fiber (s \ t) a = fiber s a \ fiber t a := by
  ext b
  simp

omit [Fintype β] in
theorem card_assemble (t : α → Finset β) : (assemble t).card = ∑ i, (t i).card := by
  unfold assemble
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ fun _ _ h =>
      congrArg Prod.snd h
  · intro i _ j _ h
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, hb⟩ := mem_image.mp hy
    exact h (congrArg Prod.fst hb.symm)

theorem card_fiber (s : Finset (α × β)) : s.card = ∑ i, (fiber s i).card := by
  simpa only [assemble_fiber] using card_assemble (fiber s)

theorem power_factor {K : Type*} [CommSemiring K]
    (s : Finset (α × β)) (w : α → Finset β → K) :
    (∑ t ∈ s.powerset, ∏ i, w i (fiber t i)) =
    ∏ i, ∑ u ∈ (fiber s i).powerset, w i u := by
  rw [prod_univ_sum (κ := fun _ => Finset β) _ w]
  refine sum_bij' (fun t _ => fiber t) (fun u _ => assemble u) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Fintype.mem_piFinset]
    exact fun i => mem_powerset.mpr (fun _ h => mem_fiber.mpr (mem_powerset.mp ht (mem_fiber.mp h)))
  · intro u hu
    apply mem_powerset.mpr
    rintro ⟨i,b⟩ hp
    exact mem_fiber.mp (mem_powerset.mp (Fintype.mem_piFinset.mp hu i) (mem_assemble.mp hp))
  · exact fun s _ => assemble_fiber s
  · exact fun u _ => fiber_assemble u
  · exact fun _ _ => rfl

end Pouzet.Scale

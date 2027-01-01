module

public import Mathlib

/-!
# Definitions for the commutator question
-/

@[expose] public section

open scoped commutatorElement

/-- The image of `g` is a commutator in every finite quotient of `G`. -/
def IsCommutatorInEveryFiniteQuotient {G : Type*} [Group G] (g : G) : Prop :=
  ∀ (N : Subgroup G) [N.Normal] [N.FiniteIndex], ∃ x y : G ⧸ N, (g : G ⧸ N) = ⁅x, y⁆

/-- In a free product of cyclic groups, an element that is a commutator in every finite
quotient is a commutator. -/
theorem commutator_of_commutator_in_every_finite_quotient
    {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] [∀ i, IsCyclic (C i)]
    (g : Monoid.CoprodI C) (h : IsCommutatorInEveryFiniteQuotient g) :
    ∃ x y : Monoid.CoprodI C, g = ⁅x, y⁆ := by
  sorry

end

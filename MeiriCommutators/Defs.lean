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

/-- In every finite quotient, the image of `w` is the commutator of a generating pair. -/
def IsGeneratingCommutatorInEveryFiniteQuotient {J : Type*} [Group J] (w : J) : Prop :=
  ∀ (N : Subgroup J) [N.Normal] [N.FiniteIndex], ∃ x y : J ⧸ N,
    (w : J ⧸ N) = ⁅x, y⁆ ∧ Subgroup.closure {x, y} = ⊤

end

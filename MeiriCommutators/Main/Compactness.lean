module

public import MeiriCommutators.Defs

/-!
# Compactness: compatible solutions in all finite quotients
-/

@[expose] public section

open scoped commutatorElement

namespace MeiriCommutators

open CategoryTheory

/-- The finite sets of solutions `⁅a, b⁆ = g` in the finite quotients, with the reduction maps. -/
def solutionSystem {G : Type*} [Group G] (g : G) : FiniteIndexNormalSubgroup G ⥤ Type _ where
  obj N := {p : (G ⧸ (N : Subgroup G)) × (G ⧸ (N : Subgroup G)) //
    (g : G ⧸ (N : Subgroup G)) = ⁅p.1, p.2⁆}
  map {N M} f := TypeCat.ofHom fun p ↦
    ⟨(QuotientGroup.map _ _ (MonoidHom.id G) (leOfHom f) p.1.1,
      QuotientGroup.map _ _ (MonoidHom.id G) (leOfHom f) p.1.2), by
      rw [← map_commutatorElement, ← p.2]; rfl⟩
  map_id N := by
    ext ⟨⟨a, b⟩, _⟩ <;> induction a using QuotientGroup.induction_on <;>
      induction b using QuotientGroup.induction_on <;> rfl
  map_comp f g := by
    ext ⟨⟨a, b⟩, _⟩ <;> induction a using QuotientGroup.induction_on <;>
      induction b using QuotientGroup.induction_on <;> rfl

/-- If `g` is a commutator in every finite quotient, there are compatible solutions in all of
them at once. -/
theorem exists_compatible_solutions {G : Type*} [Group G] (g : G)
    (h : IsCommutatorInEveryFiniteQuotient g) :
    ∃ x y : FiniteIndexNormalSubgroup G → G,
      (∀ N : FiniteIndexNormalSubgroup G, (g : G ⧸ (N : Subgroup G)) =
        ⁅(x N : G ⧸ (N : Subgroup G)), (y N : G ⧸ (N : Subgroup G))⁆) ∧
      (∀ N M : FiniteIndexNormalSubgroup G, N ≤ M →
        (x N : G ⧸ (M : Subgroup G)) = x M ∧ (y N : G ⧸ (M : Subgroup G)) = y M) := by
  have : ∀ N, Finite ((solutionSystem g).obj N) := fun N ↦ Subtype.finite
  have : ∀ N, Nonempty ((solutionSystem g).obj N) := fun N ↦ by
    obtain ⟨a, b, hab⟩ := h (N : Subgroup G)
    exact ⟨⟨(a, b), hab⟩⟩
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system (solutionSystem g)
  refine ⟨fun N ↦ (s N).1.1.out, fun N ↦ (s N).1.2.out, fun N ↦ by simpa using (s N).2,
    fun N M hNM ↦ ?_⟩
  have hs := Prod.ext_iff.mp (congrArg Subtype.val (hs (homOfLE hNM)))
  constructor
  · calc ((s N).1.1.out : G ⧸ (M : Subgroup G))
        = QuotientGroup.map _ _ (MonoidHom.id G) hNM ((s N).1.1.out : G ⧸ (N : Subgroup G)) := rfl
      _ = QuotientGroup.map _ _ (MonoidHom.id G) hNM (s N).1.1 := by rw [QuotientGroup.out_eq']
      _ = (s M).1.1 := hs.1
      _ = _ := (QuotientGroup.out_eq' _).symm
  · calc ((s N).1.2.out : G ⧸ (M : Subgroup G))
        = QuotientGroup.map _ _ (MonoidHom.id G) hNM ((s N).1.2.out : G ⧸ (N : Subgroup G)) := rfl
      _ = QuotientGroup.map _ _ (MonoidHom.id G) hNM (s N).1.2 := by rw [QuotientGroup.out_eq']
      _ = (s M).1.2 := hs.2
      _ = _ := (QuotientGroup.out_eq' _).symm

end MeiriCommutators

end

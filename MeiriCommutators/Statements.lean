module

public import MeiriCommutators.Defs
public import MeiriCommutators.RankTwo.Lemma
public import MeiriCommutators.Main.Assembly

@[expose] public section

open scoped commutatorElement

/-- In a free product of cyclic groups, an element that is a commutator in every finite
quotient is a commutator. -/
theorem commutator_of_commutator_in_every_finite_quotient
    {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] [∀ i, IsCyclic (C i)]
    (g : Monoid.CoprodI C) (h : IsCommutatorInEveryFiniteQuotient g) :
    ∃ x y : Monoid.CoprodI C, g = ⁅x, y⁆ :=
  MeiriCommutators.commutator_of_isCommutatorInEveryFiniteQuotient C g h

/-- In `⟨a⟩ ∗ ⟨b⟩`, such a `w` is conjugate to a commutator `⁅a ^ i, b ^ j⁆`. -/
theorem isConj_commutator_zpow_of_generating
    (C : Bool → Type*) [∀ i, Group (C i)] (a : C false) (b : C true)
    (ha : Subgroup.zpowers a = ⊤) (hb : Subgroup.zpowers b = ⊤)
    (w : Monoid.CoprodI C) (hw : w ≠ 1) (h : IsGeneratingCommutatorInEveryFiniteQuotient w) :
    ∃ i j : ℤ, IsConj w ⁅Monoid.CoprodI.of a ^ i, Monoid.CoprodI.of b ^ j⁆ :=
  MeiriCommutators.isConj_commutator_zpow C a b ha hb w hw h

/-- For invertible `2 × 2` matrices, `tr ⁅X, Y⁆ = 2` exactly when `X` and `Y` have a common
eigenvector over an algebraic closure. -/
theorem trace_commutator_eq_two_iff_common_eigenvector {K : Type*} [Field K]
    (X Y : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    Matrix.trace (⁅X, Y⁆ : (Matrix (Fin 2) (Fin 2) K)ˣ).val = 2 ↔
      ∃ v : Fin 2 → AlgebraicClosure K, v ≠ 0 ∧ ∃ α β : AlgebraicClosure K,
        (X.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = α • v ∧
        (Y.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = β • v :=
  MeiriCommutators.trace_commutator_eq_two_iff X Y

end

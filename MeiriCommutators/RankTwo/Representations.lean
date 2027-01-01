module

public import MeiriCommutators.RankTwo.TracePoly
public import MeiriCommutators.Defs

/-!
# Two-dimensional representations of `C_m ∗ C_n`
-/

@[expose] public section

open Matrix Polynomial
open scoped commutatorElement

namespace MeiriCommutators

section Idem

variable {K : Type*} [CommRing K]

lemma one_add_smul_mul {P : Matrix (Fin 2) (Fin 2) K} (hP : P * P = P) (a b : K) :
    (1 + a • P) * (1 + b • P) = 1 + (a + b + a * b) • P := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hP]
  module

/-- `u ↦ 1 + (u - 1) P` for an idempotent `P`. -/
noncomputable def idemHom (P : Matrix (Fin 2) (Fin 2) K) (hP : P * P = P) :
    Kˣ →* (Matrix (Fin 2) (Fin 2) K)ˣ where
  toFun u := ⟨1 + ((u : K) - 1) • P, 1 + (((u⁻¹ : Kˣ) : K) - 1) • P,
    by
      rw [one_add_smul_mul hP]
      have h : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := by simp
      rw [show ((u : K) - 1) + (((u⁻¹ : Kˣ) : K) - 1) + ((u : K) - 1) * (((u⁻¹ : Kˣ) : K) - 1) = 0
        by linear_combination h, zero_smul, add_zero],
    by
      rw [one_add_smul_mul hP]
      have h : ((u⁻¹ : Kˣ) : K) * (u : K) = 1 := by simp
      rw [show (((u⁻¹ : Kˣ) : K) - 1) + ((u : K) - 1) + (((u⁻¹ : Kˣ) : K) - 1) * ((u : K) - 1) = 0
        by linear_combination h, zero_smul, add_zero]⟩
  map_one' := by ext : 1; simp
  map_mul' u v := by
    ext : 1
    simp only [Units.val_mul, one_add_smul_mul hP]
    congr 2
    ring

@[simp] lemma idemHom_apply (P : Matrix (Fin 2) (Fin 2) K) (hP : P * P = P) (u : Kˣ) :
    (idemHom P hP u : Matrix (Fin 2) (Fin 2) K) = 1 + ((u : K) - 1) • P := rfl

/-- `E = !![1, 0; 0, 0]`. -/
def matE : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]

/-- `P_t = !![t, 1; t - t², 1 - t]`. -/
def matP (t : K) : Matrix (Fin 2) (Fin 2) K := !![t, 1; t - t ^ 2, 1 - t]

/-- `P'_t = !![t, t - t²; 1, 1 - t]`. -/
def matP' (t : K) : Matrix (Fin 2) (Fin 2) K := !![t, t - t ^ 2; 1, 1 - t]

lemma matE_idem : (matE : Matrix (Fin 2) (Fin 2) K) * matE = matE := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [matE, Matrix.mul_apply, Fin.sum_univ_two]

lemma matP_idem (t : K) : matP t * matP t = matP t := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [matP, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma matP'_idem (t : K) : matP' t * matP' t = matP' t := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [matP', Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end Idem

/-- Under `(★)`, the image of `w` under a homomorphism to a finite group is the commutator of a
pair generating the image. -/
lemma exists_commutator_of_finite {J H : Type*} [Group J] [Group H] [Finite H] {w : J}
    (h : IsGeneratingCommutatorInEveryFiniteQuotient w) (ρ : J →* H) :
    ∃ X Y : H, ρ w = ⁅X, Y⁆ ∧ Subgroup.closure {X, Y} = ρ.range := by
  obtain ⟨x, y, hw, hxy⟩ := h ρ.ker
  refine ⟨QuotientGroup.kerLift ρ x, QuotientGroup.kerLift ρ y, ?_, ?_⟩
  · rw [← map_commutatorElement, ← hw]; rfl
  · have e : (Subgroup.closure {x, y}).map (QuotientGroup.kerLift ρ) = ρ.range := by
      rw [hxy, ← MonoidHom.range_eq_map]
      ext z
      constructor
      · rintro ⟨q, rfl⟩
        induction q using QuotientGroup.induction_on with
        | H g => exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g, rfl⟩
    rw [← e, MonoidHom.map_closure, Set.image_pair]

section Eigen

variable {K L : Type*} [Field K] [Field L] (φ : K →+* L)

/-- A common eigenvector of `X` and `Y` (after base change) is an eigenvector of everything they
generate. -/
lemma eigen_of_mem_closure {X Y : (Matrix (Fin 2) (Fin 2) K)ˣ} {v : Fin 2 → L} (hv : v ≠ 0)
    (hX : ∃ μ : L, (X.val.map φ) *ᵥ v = μ • v) (hY : ∃ μ : L, (Y.val.map φ) *ᵥ v = μ • v)
    {Z : (Matrix (Fin 2) (Fin 2) K)ˣ} (hZ : Z ∈ Subgroup.closure {X, Y}) :
    ∃ μ : L, (Z.val.map φ) *ᵥ v = μ • v := by
  induction hZ using Subgroup.closure_induction with
  | mem Z hZ =>
    rcases hZ with rfl | rfl
    · exact hX
    · exact hY
  | one => exact ⟨1, by simp⟩
  | mul Z₁ Z₂ _ _ h₁ h₂ =>
    obtain ⟨μ₁, h₁⟩ := h₁
    obtain ⟨μ₂, h₂⟩ := h₂
    refine ⟨μ₁ * μ₂, ?_⟩
    rw [Units.val_mul, Matrix.map_mul, ← mulVec_mulVec, h₂, mulVec_smul, h₁, smul_smul, mul_comm]
  | inv Z _ h =>
    obtain ⟨μ, h⟩ := h
    have hinv : (Z⁻¹).val.map φ * Z.val.map φ = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one φ (map_zero φ) (map_one φ)]
    have key : v = μ • ((Z⁻¹).val.map φ *ᵥ v) := by
      conv_lhs => rw [← one_mulVec v, ← hinv, ← mulVec_mulVec, h]
      rw [mulVec_smul]
    have hμ : μ ≠ 0 := by
      rintro rfl
      exact hv (by simpa using key)
    refine ⟨μ⁻¹, ?_⟩
    conv_rhs => rw [key, smul_smul, inv_mul_cancel₀ hμ, one_smul]

end Eigen

section Rep

open Monoid

variable {K : Type*} [Field K] {C : Bool → Type*} [∀ i, Group (C i)]

/-- The representation `a ↦ 1 + (χ a - 1) E`, `b ↦ 1 + (ψ b - 1) P` of `C false ∗ C true`. -/
noncomputable def rep (χ : C false →* Kˣ) (ψ : C true →* Kˣ) (P : Matrix (Fin 2) (Fin 2) K)
    (hP : P * P = P) : CoprodI C →* (Matrix (Fin 2) (Fin 2) K)ˣ :=
  CoprodI.lift fun i ↦ Bool.rec (motive := fun i ↦ C i →* (Matrix (Fin 2) (Fin 2) K)ˣ)
    ((idemHom matE matE_idem).comp χ) ((idemHom P hP).comp ψ) i

variable (χ : C false →* Kˣ) (ψ : C true →* Kˣ) (P : Matrix (Fin 2) (Fin 2) K) (hP : P * P = P)

@[simp] lemma rep_of_false (x : C false) :
    rep χ ψ P hP (CoprodI.of x) = idemHom matE matE_idem (χ x) := by
  simp [rep]

@[simp] lemma rep_of_true (y : C true) :
    rep χ ψ P hP (CoprodI.of y) = idemHom P hP (ψ y) := by
  simp [rep]

lemma rep_prod (l : List (C false × C true)) :
    (rep χ ψ P hP (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod).val =
      (l.map fun p ↦ (1 + ((χ p.1 : K) - 1) • matE) * (1 + ((ψ p.2 : K) - 1) • P)).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

end Rep

section Eval

variable {K : Type*} [Field K]

lemma pairProd_eval (l : List (K × K)) (t : K) :
    (pairProd l).map (eval t) = (l.map fun p ↦ (1 + p.1 • matE) * (1 + p.2 • matP t)).prod := by
  induction l with
  | nil => simp [pairProd, Matrix.map_one]
  | cons p l ih =>
    rw [pairProd_cons, List.map_cons, List.prod_cons, ← ih]
    have e : (matA p.1 * matB p.2 * pairProd l).map (eval t) =
        ((matA p.1).map (evalRingHom t) * (matB p.2).map (evalRingHom t)) *
          (pairProd l).map (evalRingHom t) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
    rw [e]
    congr 2
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matA, matE]
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matB, matP] <;> ring

lemma pairProd'_cons (p : K × K) (l : List (K × K)) :
    pairProd' (p :: l) = matA p.1 * matB' p.2 * pairProd' l := by
  simp [pairProd', List.map_cons, List.prod_cons]

lemma pairProd'_eval (l : List (K × K)) (t : K) :
    (pairProd' l).map (eval t) = (l.map fun p ↦ (1 + p.1 • matE) * (1 + p.2 • matP' t)).prod := by
  induction l with
  | nil => simp [pairProd', Matrix.map_one]
  | cons p l ih =>
    rw [pairProd'_cons, List.map_cons, List.prod_cons, ← ih]
    have e : (matA p.1 * matB' p.2 * pairProd' l).map (eval t) =
        ((matA p.1).map (evalRingHom t) * (matB' p.2).map (evalRingHom t)) *
          (pairProd' l).map (evalRingHom t) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
    rw [e]
    congr 2
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matA, matE]
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matB', matP'] <;> ring

end Eval

end MeiriCommutators

end

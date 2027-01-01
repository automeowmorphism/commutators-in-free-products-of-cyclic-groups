module

public import Mathlib

/-!
# The trace criterion for `2 × 2` matrices

For invertible `X, Y`, `tr ⁅X, Y⁆ = 2` exactly when `X` and `Y` have a common eigenvector over
an algebraic closure.
-/

public section

namespace MeiriCommutators

open Matrix

variable {F : Type*} [Field F]

/-- Polynomial identity behind the trace criterion. -/
lemma trace_mul_adj (X Y : Matrix (Fin 2) (Fin 2) F) :
    trace (X * Y * adjugate X * adjugate Y) - 2 * (X.det * Y.det) = -(X * Y - Y * X).det := by
  rw [eta_fin_two X, eta_fin_two Y]
  simp [adjugate_fin_two, trace_fin_two, det_fin_two]
  ring

/-- Two vectors killed by a nonzero `2 × 2` matrix are proportional. -/
lemma exists_smul_of_mulVec_eq_zero {N : Matrix (Fin 2) (Fin 2) F} (hN : N ≠ 0)
    {v w : Fin 2 → F} (hv : v ≠ 0) (hNv : N *ᵥ v = 0) (hNw : N *ᵥ w = 0) :
    ∃ μ : F, w = μ • v := by
  have h0 := congrFun hNv 0
  have h1 := congrFun hNv 1
  have h0' := congrFun hNw 0
  have h1' := congrFun hNw 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1 h0' h1'
  -- the determinant of `[v w]` vanishes
  have hdet : v 0 * w 1 - v 1 * w 0 = 0 := by
    by_contra hd
    apply hN
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · have : N 0 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h0 - v 1 * h0'
      exact (mul_eq_zero.1 this).resolve_right hd
    · have : N 0 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination -w 0 * h0 + v 0 * h0'
      exact (mul_eq_zero.1 this).resolve_right hd
    · have : N 1 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination w 1 * h1 - v 1 * h1'
      exact (mul_eq_zero.1 this).resolve_right hd
    · have : N 1 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by linear_combination -w 0 * h1 + v 0 * h1'
      exact (mul_eq_zero.1 this).resolve_right hd
  by_cases h : v 0 = 0
  · have hv1 : v 1 ≠ 0 := by
      intro h'; apply hv; ext i; fin_cases i <;> simp [h, h']
    refine ⟨w 1 / v 1, ?_⟩
    ext i; fin_cases i <;> simp
    · have : v 1 * w 0 = 0 := by linear_combination -hdet + w 1 * h
      rw [h, mul_zero]; exact (mul_eq_zero.1 this).resolve_left hv1
    · field_simp
  · refine ⟨w 0 / v 0, ?_⟩
    ext i; fin_cases i <;> simp
    · field_simp
    · field_simp; linear_combination hdet

/-- For `C = XY - YX`, `XC + CX = (tr X) C`. -/
lemma mul_lie_add_lie_mul (X Y : Matrix (Fin 2) (Fin 2) F) :
    X * (X * Y - Y * X) + (X * Y - Y * X) * X = trace X • (X * Y - Y * X) := by
  rw [eta_fin_two X, eta_fin_two Y]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [trace_fin_two] <;> ring

/-- Over an algebraically closed field every `2 × 2` matrix has an eigenvector. -/
lemma exists_eigenvector [IsAlgClosed F] (X : Matrix (Fin 2) (Fin 2) F) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∃ α : F, X *ᵥ v = α • v := by
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  exact ⟨v, hv.2, α, by simpa using hv.apply_eq_smul⟩

/-- A common eigenvector of `X` and `Y` is killed by `XY - YX`. -/
lemma mulVec_lie_eq_zero {X Y : Matrix (Fin 2) (Fin 2) F} {v : Fin 2 → F} {α β : F}
    (hX : X *ᵥ v = α • v) (hY : Y *ᵥ v = β • v) : (X * Y - Y * X) *ᵥ v = 0 := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hX, hY, mulVec_smul, mulVec_smul, hX, hY,
    smul_comm, sub_self]

/-- If `XY - YX` is singular, `X` and `Y` have a common eigenvector. -/
lemma exists_common_eigenvector [IsAlgClosed F] {X Y : Matrix (Fin 2) (Fin 2) F}
    (h : (X * Y - Y * X).det = 0) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ ∃ α β : F, X *ᵥ v = α • v ∧ Y *ᵥ v = β • v := by
  by_cases hC : X * Y - Y * X = 0
  · -- `X` and `Y` commute
    have hXY : X * Y = Y * X := sub_eq_zero.1 hC
    obtain ⟨v, hv, α, hα⟩ := exists_eigenvector X
    by_cases hN : X - α • 1 = 0
    · obtain ⟨w, hw, β, hβ⟩ := exists_eigenvector Y
      refine ⟨w, hw, α, β, ?_, hβ⟩
      rw [sub_eq_zero.1 hN, smul_mulVec, one_mulVec]
    · have hNv : (X - α • 1) *ᵥ v = 0 := by
        rw [sub_mulVec, hα, smul_mulVec, one_mulVec, sub_self]
      have hNw : (X - α • 1) *ᵥ (Y *ᵥ v) = 0 := by
        rw [sub_mulVec, mulVec_mulVec, hXY, ← mulVec_mulVec, hα, mulVec_smul, smul_mulVec,
          one_mulVec, sub_self]
      obtain ⟨β, hβ⟩ := exists_smul_of_mulVec_eq_zero hN hv hNv hNw
      exact ⟨v, hv, α, β, hα, hβ⟩
  · obtain ⟨v, hv, hCv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have key : ∀ Z : Matrix (Fin 2) (Fin 2) F,
        Z * (X * Y - Y * X) + (X * Y - Y * X) * Z = trace Z • (X * Y - Y * X) →
        ∃ γ : F, Z *ᵥ v = γ • v := by
      intro Z hZ
      apply exists_smul_of_mulVec_eq_zero hC hv hCv
      have := congrArg (· *ᵥ v) hZ
      simp only [add_mulVec, ← mulVec_mulVec, hCv, mulVec_zero, zero_add, smul_mulVec,
        smul_zero] at this
      exact this
    obtain ⟨α, hα⟩ := key X (mul_lie_add_lie_mul X Y)
    obtain ⟨β, hβ⟩ := key Y (by
      rw [eta_fin_two X, eta_fin_two Y]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [trace_fin_two] <;> ring)
    exact ⟨v, hv, α, β, hα, hβ⟩

open scoped commutatorElement

/-- Over any field, `tr ⁅X, Y⁆ = 2` exactly when `XY - YX` is singular. -/
lemma trace_commutator_eq_two_iff_det (X Y : (Matrix (Fin 2) (Fin 2) F)ˣ) :
    trace (⁅X, Y⁆ : (Matrix (Fin 2) (Fin 2) F)ˣ).val = 2 ↔
      (X.val * Y.val - Y.val * X.val).det = 0 := by
  have hX : X.val.det ≠ 0 := (Matrix.isUnits_det_units X).ne_zero
  have hY : Y.val.det ≠ 0 := (Matrix.isUnits_det_units Y).ne_zero
  have hinv : ∀ Z : (Matrix (Fin 2) (Fin 2) F)ˣ, (Z⁻¹).val = Z.val.det⁻¹ • adjugate Z.val := by
    intro Z
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  have htr : trace (⁅X, Y⁆ : (Matrix (Fin 2) (Fin 2) F)ˣ).val =
      (X.val.det * Y.val.det)⁻¹ * trace (X.val * Y.val * adjugate X.val * adjugate Y.val) := by
    rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hinv, hinv]
    simp only [mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul, smul_smul, mul_inv]
    ring
  rw [htr, ← neg_eq_zero, ← trace_mul_adj]
  constructor
  · intro h
    field_simp at h
    linear_combination h
  · intro h
    field_simp
    linear_combination h

/-- For invertible `2 × 2` matrices, `tr ⁅X, Y⁆ = 2` exactly when `X` and `Y` have a common
eigenvector over an algebraic closure. -/
theorem trace_commutator_eq_two_iff {K : Type*} [Field K] (X Y : (Matrix (Fin 2) (Fin 2) K)ˣ) :
    Matrix.trace (⁅X, Y⁆ : (Matrix (Fin 2) (Fin 2) K)ˣ).val = 2 ↔
      ∃ v : Fin 2 → AlgebraicClosure K, v ≠ 0 ∧ ∃ α β : AlgebraicClosure K,
        (X.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = α • v ∧
        (Y.val.map (algebraMap K (AlgebraicClosure K))).mulVec v = β • v := by
  set φ := algebraMap K (AlgebraicClosure K)
  have hmap : (X.val.map φ * Y.val.map φ - Y.val.map φ * X.val.map φ).det =
      φ (X.val * Y.val - Y.val * X.val).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_mul]
  rw [trace_commutator_eq_two_iff_det]
  constructor
  · intro h
    apply exists_common_eigenvector
    rw [hmap, h, map_zero]
  · rintro ⟨v, hv, α, β, hα, hβ⟩
    have h0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, mulVec_lie_eq_zero hα hβ⟩
    rw [hmap] at h0
    exact (map_eq_zero_iff φ φ.injective).1 h0

end MeiriCommutators

end

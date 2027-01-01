module

public import Mathlib

/-!
# The trace polynomial

For `W(t) = ∏ (1 + α E)(1 + β P_t)` over `k` pairs, `tr W - 2` has degree `k`, and its roots at
`t = 0, 1` are simple under the conditions the rank-two lemma supplies.
-/

@[expose] public section

open Polynomial Matrix

namespace MeiriCommutators

variable {F : Type*} [Field F]

/-- `B = 1 + β P` with `P = !![X, 1; X(1 - X), 1 - X]`. -/
noncomputable def matB (β : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![1 + C β * X, C β; C β * X - C β * X ^ 2, 1 + C β - C β * X]

/-- `A = 1 + α E` with `E = !![1, 0; 0, 0]`. -/
noncomputable def matA (α : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![1 + C α, 0; 0, 1]

/-- The product `∏ (1 + α E)(1 + β P)` over a list of pairs. -/
noncomputable def pairProd (l : List (F × F)) : Matrix (Fin 2) (Fin 2) F[X] :=
  (l.map fun p ↦ matA p.1 * matB p.2).prod

/-- Degree bounds and top coefficients for a product of `k` pairs. -/
structure TopCoeffs (k : ℕ) (M : Matrix (Fin 2) (Fin 2) F[X]) (s u : F) : Prop where
  h00 : ∀ n, k < n → (M 0 0).coeff n = 0
  h01 : ∀ n, k ≤ n → (M 0 1).coeff n = 0
  h10 : ∀ n, k + 1 < n → (M 1 0).coeff n = 0
  h11 : ∀ n, k < n → (M 1 1).coeff n = 0
  hs : (M 0 0).coeff k + (M 1 0).coeff (k + 1) = s
  hu : (X ^ 1 * M 0 1).coeff k + (M 1 1).coeff k = u

lemma topCoeffs_one : TopCoeffs 0 (1 : Matrix (Fin 2) (Fin 2) F[X]) 1 1 where
  h00 n hn := by simp [coeff_one, hn.ne']
  h01 n _ := by simp
  h10 n _ := by simp
  h11 n hn := by simp [coeff_one, hn.ne']
  hs := by simp
  hu := by simp

lemma matA_mul_matB_mul (α β : F) (M : Matrix (Fin 2) (Fin 2) F[X]) :
    matA α * matB β * M =
      !![(1 + C α) * ((1 + C β * X) * M 0 0 + C β * M 1 0),
          (1 + C α) * ((1 + C β * X) * M 0 1 + C β * M 1 1);
         (C β * X - C β * X ^ 2) * M 0 0 + (1 + C β - C β * X) * M 1 0,
         (C β * X - C β * X ^ 2) * M 0 1 + (1 + C β - C β * X) * M 1 1] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [matA, matB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Coefficients of the polynomials that occur in `B`. -/
lemma coeff_shift (a b c : F) (p : F[X]) (n : ℕ) :
    ((C a + C b * X + C c * X ^ 2) * p).coeff n =
      a * p.coeff n + (if 1 ≤ n then b * p.coeff (n - 1) else 0) +
        (if 2 ≤ n then c * p.coeff (n - 2) else 0) := by
  have e : (C a + C b * X + C c * X ^ 2) * p = C a * p + C b * (p * X ^ 1) + C c * (p * X ^ 2) := by
    ring
  rw [e, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_mul_X_pow',
    coeff_mul_X_pow']
  split_ifs <;> simp

lemma matA_mul_matB_mul' (α β : F) (M : Matrix (Fin 2) (Fin 2) F[X]) :
    matA α * matB β * M =
      !![C (1 + α) * M 0 0 + C ((1 + α) * β) * (X ^ 1 * M 0 0) + C ((1 + α) * β) * M 1 0,
          C (1 + α) * M 0 1 + C ((1 + α) * β) * (X ^ 1 * M 0 1) + C ((1 + α) * β) * M 1 1;
         C β * (X ^ 1 * M 0 0) - C β * (X ^ 2 * M 0 0) + C (1 + β) * M 1 0
            - C β * (X ^ 1 * M 1 0),
         C β * (X ^ 1 * M 0 1) - C β * (X ^ 2 * M 0 1) + C (1 + β) * M 1 1
            - C β * (X ^ 1 * M 1 1)] := by
  rw [matA_mul_matB_mul]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [C_add, C_mul, C_1] <;> simp <;> ring

lemma TopCoeffs.step {k : ℕ} {M : Matrix (Fin 2) (Fin 2) F[X]} {s u : F}
    (h : TopCoeffs k M s u) (α β : F) :
    TopCoeffs (k + 1) (matA α * matB β * M) (α * β * s) (α * β * u) := by
  obtain ⟨h00, h01, h10, h11, hs, hu⟩ := h
  rw [matA_mul_matB_mul']
  rw [coeff_X_pow_mul'] at hu
  constructor
  all_goals first
    | (intro n hn
       simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
         head_cons, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
       split_ifs <;> simp (disch := omega) [h00, h01, h10, h11])
    | skip
  · simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      head_cons, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
    simp (disch := omega) only [h00, h01, h10, h11, ite_true, Nat.add_sub_cancel, mul_zero,
      add_zero, zero_add, sub_zero, zero_sub, show 1 ≤ k + 1 by omega, show 2 ≤ k + 2 by omega,
      show 1 ≤ k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + 1 - 1 = k by omega]
    rw [← hs]
    ring
  · simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
      head_cons, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
    rw [← hu]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp (disch := omega) only [h00, h01, h10, h11, ite_true, ite_false, mul_zero, add_zero,
        zero_add, sub_zero, zero_sub, le_refl, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega,
        show (0 + 1 - 1) = 0 by omega]
      ring
    · simp (disch := omega) only [h00, h01, h10, h11, ite_true, mul_zero, add_zero, zero_add,
        sub_zero, zero_sub, show 1 ≤ k by omega, show 1 ≤ k + 1 by omega,
        show 2 ≤ k + 1 by omega, show k + 1 - 1 = k by omega, show k + 1 - 2 = k - 1 by omega,
        show 1 ≤ k + 1 - 1 by omega, show k + 1 - 1 - 1 = k - 1 by omega]
      ring

/-- The product of the `α β` over a list of pairs. -/
def pairCoeff (l : List (F × F)) : F := (l.map fun p ↦ p.1 * p.2).prod

lemma pairProd_cons (p : F × F) (l : List (F × F)) :
    pairProd (p :: l) = matA p.1 * matB p.2 * pairProd l := by
  simp [pairProd, List.map_cons, List.prod_cons]

lemma topCoeffs_pairProd (l : List (F × F)) :
    TopCoeffs l.length (pairProd l) (pairCoeff l) (pairCoeff l) := by
  induction l with
  | nil => simpa [pairProd, pairCoeff] using topCoeffs_one
  | cons p l ih =>
    rw [pairProd_cons]
    simpa [pairCoeff, mul_assoc] using ih.step p.1 p.2

/-- The trace of a product of `k ≥ 1` pairs has degree at most `k`, with `t ^ k`-coefficient
`∏ α β`. -/
lemma trace_pairProd (l : List (F × F)) (hl : l ≠ []) :
    (∀ n, l.length < n → (trace (pairProd l)).coeff n = 0) ∧
      (trace (pairProd l)).coeff l.length = pairCoeff l := by
  have h := topCoeffs_pairProd l
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [trace_fin_two, coeff_add, h.h00 n hn, h.h11 n hn, add_zero]
  obtain ⟨p, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h00, h01, h10, h11, hs, hu⟩ := topCoeffs_pairProd l
  rw [pairProd_cons, matA_mul_matB_mul', trace_fin_two, coeff_X_pow_mul'] at *
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    head_cons, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', List.length_cons]
  rcases Nat.eq_zero_or_pos l.length with hk | hk
  · rw [hk] at h00 h01 h10 h11 hs hu ⊢
    simp (disch := omega) only [h00, h01, h10, h11, ite_true, ite_false, mul_zero, add_zero,
      zero_add, sub_zero, zero_sub, le_refl, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega,
      show (0 + 1 - 1) = 0 by omega] at hu ⊢
    simp only [pairCoeff, List.map_cons, List.prod_cons] at hs hu ⊢
    linear_combination ((1 + p.1) * p.2) * hs - p.2 * hu
  · simp (disch := omega) only [h00, h01, h10, h11, ite_true, mul_zero, add_zero, zero_add,
      sub_zero, zero_sub, show 1 ≤ l.length by omega, show 1 ≤ l.length + 1 by omega,
      show 2 ≤ l.length + 1 by omega, show l.length + 1 - 1 = l.length by omega,
      show l.length + 1 - 2 = l.length - 1 by omega] at hu ⊢
    simp only [pairCoeff, List.map_cons, List.prod_cons] at hs hu ⊢
    linear_combination ((1 + p.1) * p.2) * hs - p.2 * hu

/-- `B' = 1 + β P'` with the lower family `P' = !![X, X(1 - X); 1, 1 - X]`. -/
noncomputable def matB' (β : F) : Matrix (Fin 2) (Fin 2) F[X] :=
  !![1 + C β * X, C β * X - C β * X ^ 2; C β, 1 + C β - C β * X]

/-- The product `∏ (1 + α E)(1 + β P')`. -/
noncomputable def pairProd' (l : List (F × F)) : Matrix (Fin 2) (Fin 2) F[X] :=
  (l.map fun p ↦ matA p.1 * matB' p.2).prod

/-- `D = diag(1, X(1 - X))`. -/
noncomputable def matD : Matrix (Fin 2) (Fin 2) F[X] := !![1, 0; 0, X - X ^ 2]

lemma matD_mul_pairProd' (l : List (F × F)) : matD * pairProd' l = pairProd l * matD := by
  induction l with
  | nil => simp [pairProd, pairProd']
  | cons p l ih =>
    have hA : matD * matA (F := F) p.1 = matA p.1 * matD := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matD, matA, Matrix.mul_apply, Fin.sum_univ_two]
    have hB : matD * matB' (F := F) p.2 = matB p.2 * matD := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matD, matB, matB', Matrix.mul_apply, Fin.sum_univ_two] <;>
        ring
    simp only [pairProd', pairProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, ← mul_assoc, hA, mul_assoc (matA _), hB, mul_assoc, mul_assoc, ih,
      ← mul_assoc, ← mul_assoc]

lemma pairProd_one_zero (l : List (F × F)) :
    pairProd l 1 0 = (X - X ^ 2) * pairProd' l 1 0 := by
  have := congrFun (congrFun (matD_mul_pairProd' l) 1) 0
  simpa [matD, Matrix.mul_apply, Fin.sum_univ_two] using this.symm

/-- A root of multiplicity at least two cannot occur in `(X - a) h - u v` when `X - a` divides
`u` and `v` but `h a ≠ 0`. -/
lemma not_sq_dvd {a : F} {f h u v : F[X]} (hf : f = (X - C a) * h - u * v)
    (hu : (X - C a) ∣ u) (hv : (X - C a) ∣ v) (ha : h.eval a ≠ 0) : ¬ (X - C a) ^ 2 ∣ f := by
  intro hd
  have huv : (X - C a) ^ 2 ∣ u * v := by rw [sq]; exact mul_dvd_mul hu hv
  have h2 : (X - C a) * (X - C a) ∣ (X - C a) * h := by
    rw [← sq]
    have : (X - C a) * h = f + u * v := by rw [hf]; ring
    rw [this]
    exact dvd_add hd huv
  have := (mul_dvd_mul_iff_left (X_sub_C_ne_zero a)).1 h2
  exact ha (by simpa [dvd_iff_isRoot] using this)

/-- `diag(1 + α, 1)` and `1 + β P_t` have a common eigenvector only for `t = 0, 1`. -/
lemma eq_zero_or_eq_one_of_common_eigenvector {K : Type*} [Field K] {α β t : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) {v : Fin 2 → K} (hv : v ≠ 0) {μ ν : K}
    (hA : !![1 + α, 0; 0, 1] *ᵥ v = μ • v)
    (hB : !![1 + β * t, β; β * t - β * t ^ 2, 1 + β - β * t] *ᵥ v = ν • v) :
    t = 0 ∨ t = 1 := by
  have a0 := congrFun hA 0
  have a1 := congrFun hA 1
  have b0 := congrFun hB 0
  have b1 := congrFun hB 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 b0 b1
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    rw [h1] at b1
    have : β * (t * (1 - t)) * v 0 = 0 := by linear_combination b1
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hβ
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (by linear_combination -h)
    · exact absurd h h0
  · have hμ : μ = 1 := by
      have : (1 - μ) * v 1 = 0 := by linear_combination a1
      have := (mul_eq_zero.1 this).resolve_right h1
      linear_combination -this
    rw [hμ] at a0
    have h0 : v 0 = 0 := by
      rcases a0 with h | h
      · exact absurd (by linear_combination h) hα
      · exact h
    rw [h0] at b0
    have : β * v 1 = 0 := by linear_combination b0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hβ
    · exact absurd h h1

/-- A split polynomial whose roots are among `0, 1`, neither of them double, has degree at
most two. -/
lemma natDegree_le_two {f : F[X]} (hf : f ≠ 0) (hs : f.Splits)
    (hroots : ∀ t, f.IsRoot t → t = 0 ∨ t = 1)
    (h0 : ¬ (X - C 0) ^ 2 ∣ f) (h1 : ¬ (X - C 1) ^ 2 ∣ f) : f.natDegree ≤ 2 := by
  classical
  have hm : ∀ a : F, rootMultiplicity a f ≤ ({0, 1} : Multiset F).count a := by
    intro a
    by_cases ha : f.IsRoot a
    · have hlt : rootMultiplicity a f < 2 := by
        by_contra hge
        rcases hroots a ha with rfl | rfl
        · exact h0 ((le_rootMultiplicity_iff hf).1 (not_lt.1 hge))
        · exact h1 ((le_rootMultiplicity_iff hf).1 (not_lt.1 hge))
      rcases hroots a ha with rfl | rfl <;> simp <;> omega
    · simp [rootMultiplicity_eq_zero ha]
  have hle : f.roots ≤ {0, 1} := Multiset.le_iff_count.2 fun a ↦ by
    rw [count_roots]; exact hm a
  rw [hs.natDegree_eq_card_roots]
  simpa using Multiset.card_le_card hle

lemma coeff_two_of_pos {n : ℕ} (hn : 0 < n) : (2 : F[X]).coeff n = 0 := by
  rw [← map_ofNat C 2, coeff_C, ite_eq_right_iff.2 (fun h ↦ absurd h hn.ne')]

lemma det_sub_one_fin_two {R : Type*} [CommRing R] (W : Matrix (Fin 2) (Fin 2) R) :
    (W - 1).det = W.det - trace W + 1 := by
  simp [det_fin_two, trace_fin_two, Matrix.one_apply]; ring

/-- The polynomial core of the rank-two lemma. Let `W = ∏ (1 + α E)(1 + β P)` over `k ≥ 1`
pairs, with all `α β ≠ 0`, `det W = 1`, and `f = tr W - 2` split. Suppose the roots of `f` are
among `0, 1`, that at `t = 0, 1` the diagonals of `W` and `W'` are `1`, and that the
off-diagonal entries `W₀₁`, `W'₁₀` do not vanish there. Then `k ≤ 2`. -/
lemma length_le_two (l : List (F × F)) (hl : l ≠ []) (hαβ : pairCoeff l ≠ 0)
    (hdet : (pairProd l).det = 1) (hs : (trace (pairProd l) - 2).Splits)
    (hroots : ∀ t, (trace (pairProd l) - 2).IsRoot t → t = 0 ∨ t = 1)
    (hdiag : ∀ a ∈ ({0, 1} : Set F), (pairProd l 0 0).eval a = 1 ∧ (pairProd l 1 1).eval a = 1)
    (h01 : ∀ a ∈ ({0, 1} : Set F), (pairProd l 0 1).eval a ≠ 0)
    (h10 : ∀ a ∈ ({0, 1} : Set F), (pairProd' l 1 0).eval a ≠ 0) :
    l.length ≤ 2 := by
  have hcoeff := (trace_pairProd l hl).2
  have htop := (trace_pairProd l hl).1
  have h := det_sub_one_fin_two (pairProd l)
  have e : pairProd l 1 0 = (X - X ^ 2) * pairProd' l 1 0 := pairProd_one_zero l
  rw [hdet, det_fin_two] at h
  simp at h
  set W := pairProd l
  set f := trace W - 2
  have hf : f = W 0 1 * ((X - X ^ 2) * pairProd' l 1 0) - (W 0 0 - 1) * (W 1 1 - 1) := by
    rw [← e]
    linear_combination h
  have hlen : 1 ≤ l.length := List.length_pos_iff.2 hl
  have hf0 : f ≠ 0 := by
    intro h0
    have : f.coeff l.length = pairCoeff l := by
      simp only [f, coeff_sub, hcoeff]
      rw [coeff_two_of_pos (by omega), sub_zero]
    rw [h0, coeff_zero] at this
    exact hαβ this.symm
  have hdeg : f.natDegree = l.length := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro n hn
      have hn' : l.length < n := by exact_mod_cast hn
      simp only [f, coeff_sub, htop n hn']
      rw [coeff_two_of_pos (by omega), sub_zero]
    · apply le_natDegree_of_ne_zero
      simp only [f, coeff_sub, hcoeff]
      rw [coeff_two_of_pos (by omega), sub_zero]
      exact hαβ
  have hdvd : ∀ a ∈ ({0, 1} : Set F), (X - C a) ∣ (W 0 0 - 1) ∧ (X - C a) ∣ (W 1 1 - 1) := by
    intro a ha
    obtain ⟨d0, d1⟩ := hdiag a ha
    exact ⟨dvd_iff_isRoot.2 (by simp [d0]), dvd_iff_isRoot.2 (by simp [d1])⟩
  have h0 : ¬ (X - C 0) ^ 2 ∣ f := by
    obtain ⟨u, v⟩ := hdvd 0 (by simp)
    refine not_sq_dvd (h := W 0 1 * ((1 - X) * pairProd' l 1 0)) ?_ u v ?_
    · rw [hf]; simp only [map_zero, sub_zero]; ring
    · simpa using ⟨h01 0 (by simp), h10 0 (by simp)⟩
  have h1 : ¬ (X - C 1) ^ 2 ∣ f := by
    obtain ⟨u, v⟩ := hdvd 1 (by simp)
    refine not_sq_dvd (h := W 0 1 * (-X * pairProd' l 1 0)) ?_ u v ?_
    · rw [hf]; simp only [map_one]; ring
    · simpa using ⟨h01 1 (by simp), h10 1 (by simp)⟩
  rw [← hdeg]
  exact natDegree_le_two hf0 hs hroots h0 h1

end MeiriCommutators

end

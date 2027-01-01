module

public import MeiriCommutators.RankTwo.Tools
public import MeiriCommutators.RankTwo.TraceCriterion

/-!
# The rank-two lemma

In `⟨a⟩ ∗ ⟨b⟩`, an element that is the commutator of a generating pair in every finite quotient
is conjugate to `⁅a ^ i, b ^ j⁆`.
-/

@[expose] public section

open Matrix Polynomial Monoid
open scoped commutatorElement

namespace MeiriCommutators

section Entries

variable {K : Type*} [CommRing K] (α β t : K)

lemma fac_entries :
    ((1 + α • matE) * (1 + β • matP t) : Matrix (Fin 2) (Fin 2) K) 0 0 = (1 + α) * (1 + β * t) ∧
    ((1 + α • matE) * (1 + β • matP t) : Matrix (Fin 2) (Fin 2) K) 0 1 = (1 + α) * β ∧
    ((1 + α • matE) * (1 + β • matP t) : Matrix (Fin 2) (Fin 2) K) 1 0 = β * (t - t ^ 2) ∧
    ((1 + α • matE) * (1 + β • matP t) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 + β * (1 - t) := by
  simp [matE, matP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma fac'_entries :
    ((1 + α • matE) * (1 + β • matP' t) : Matrix (Fin 2) (Fin 2) K) 0 0 = (1 + α) * (1 + β * t) ∧
    ((1 + α • matE) * (1 + β • matP' t) : Matrix (Fin 2) (Fin 2) K) 0 1 = (1 + α) * (β * (t - t ^ 2)) ∧
    ((1 + α • matE) * (1 + β • matP' t) : Matrix (Fin 2) (Fin 2) K) 1 0 = β ∧
    ((1 + α • matE) * (1 + β • matP' t) : Matrix (Fin 2) (Fin 2) K) 1 1 = 1 + β * (1 - t) := by
  simp [matE, matP', Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma map_one_add_smul_matE {L : Type*} [CommRing L] (φ : K →+* L) (c : K) :
    (1 + c • matE : Matrix (Fin 2) (Fin 2) K).map φ = !![1 + φ c, 0; 0, 1] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [matE, Matrix.one_apply]

lemma map_one_add_smul_matP {L : Type*} [CommRing L] (φ : K →+* L) (c : K) :
    (1 + c • matP t : Matrix (Fin 2) (Fin 2) K).map φ =
      !![1 + φ c * φ t, φ c; φ c * φ t - φ c * φ t ^ 2, 1 + φ c - φ c * φ t] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [matP, Matrix.one_apply] <;> ring

end Entries

lemma val_map_list_prod {M L : Type*} [Monoid M] [CommRing L] (f : M →* Lˣ) (xs : List M) :
    ((f xs.prod : Lˣ) : L) = (xs.map fun x ↦ ((f x : Lˣ) : L)).prod := by
  have := map_list_prod ((Units.coeHom L).comp f) xs
  simpa [List.map_map, Function.comp_def] using this

/-- The heart of the rank-two lemma, over a finite field `L` with characters `χ`, `ψ`. -/
lemma length_le_two_of_field {C : Bool → Type*} [∀ i, Group (C i)] {L : Type*} [Field L]
    [Finite L] (χ : C false →* Lˣ) (ψ : C true →* Lˣ) (l : List (C false × C true))
    (hl : l ≠ []) (hχ : ∀ p ∈ l, χ p.1 ≠ 1) (hψ : ∀ p ∈ l, ψ p.2 ≠ 1)
    (hX : χ (l.map Prod.fst).prod = 1) (hY : ψ (l.map Prod.snd).prod = 1)
    (hs : (trace (pairProd (l.map fun p ↦ ((χ p.1 : L) - 1, (ψ p.2 : L) - 1))) - 2).Splits)
    (h : IsGeneratingCommutatorInEveryFiniteQuotient
      (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod) : l.length ≤ 2 := by
  set lL := l.map fun p ↦ ((χ p.1 : L) - 1, (ψ p.2 : L) - 1) with hlL
  set w := (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod with hw
  have hlen : lL.length = l.length := by simp [lL]
  obtain ⟨p₁, hp₁⟩ := List.exists_mem_of_ne_nil l hl
  have hα₁ : (χ p₁.1 : L) - 1 ≠ 0 := sub_ne_zero.2 fun e ↦ hχ p₁ hp₁ (Units.val_eq_one.1 e)
  have hβ₁ : (ψ p₁.2 : L) - 1 ≠ 0 := sub_ne_zero.2 fun e ↦ hψ p₁ hp₁ (Units.val_eq_one.1 e)
  -- the representations, evaluated
  have hW : ∀ t : L, (pairProd lL).map (eval t) = (rep χ ψ (matP t) (matP_idem t) w).val := by
    intro t
    rw [pairProd_eval, hw, rep_prod, hlL, List.map_map]
    rfl
  have hW' : ∀ t : L, (pairProd' lL).map (eval t) = (rep χ ψ (matP' t) (matP'_idem t) w).val := by
    intro t
    rw [pairProd'_eval, hw, rep_prod, hlL, List.map_map]
    rfl
  -- products of the characters
  have hXL : (l.map fun p ↦ (χ p.1 : L)).prod = 1 := by
    have := val_map_list_prod χ (l.map Prod.fst)
    rw [hX, List.map_map] at this
    simpa [Function.comp_def] using this.symm
  have hYL : (l.map fun p ↦ (ψ p.2 : L)).prod = 1 := by
    have := val_map_list_prod ψ (l.map Prod.snd)
    rw [hY, List.map_map] at this
    simpa [Function.comp_def] using this.symm
  -- the determinant
  have hdet : (pairProd lL).det = 1 := by
    rw [det_pairProd, hlL, List.map_map]
    simp only [Function.comp_def, add_sub_cancel]
    rw [List.prod_map_mul, hXL, hYL, mul_one, map_one]
  -- the roots
  have hroots : ∀ t, (trace (pairProd lL) - 2).IsRoot t → t = 0 ∨ t = 1 := by
    intro t ht
    obtain ⟨X, Y, hXY, hcl⟩ := exists_commutator_of_finite h (rep χ ψ (matP t) (matP_idem t))
    have htr : trace (⁅X, Y⁆ : (Matrix (Fin 2) (Fin 2) L)ˣ).val = 2 := by
      rw [← hXY, ← hW, show (pairProd lL).map (eval t) = (pairProd lL).map (evalRingHom t) from rfl,
        ← AddMonoidHom.map_trace, coe_evalRingHom]
      have := ht
      simp only [IsRoot, eval_sub, eval_ofNat] at this
      simpa [sub_eq_zero] using this
    obtain ⟨v, hv, α, β, hXv, hYv⟩ := (trace_commutator_eq_two_iff X Y).1 htr
    set φ := algebraMap L (AlgebraicClosure L)
    have hmem : ∀ z, rep χ ψ (matP t) (matP_idem t) z ∈ Subgroup.closure {X, Y} :=
      fun z ↦ hcl ▸ ⟨z, rfl⟩
    obtain ⟨μ, hA⟩ := eigen_of_mem_closure φ hv ⟨α, hXv⟩ ⟨β, hYv⟩ (hmem (CoprodI.of p₁.1))
    obtain ⟨ν, hB⟩ := eigen_of_mem_closure φ hv ⟨α, hXv⟩ ⟨β, hYv⟩ (hmem (CoprodI.of p₁.2))
    rw [rep_of_false, idemHom_apply, map_one_add_smul_matE] at hA
    rw [rep_of_true, idemHom_apply, map_one_add_smul_matP] at hB
    have hφ : Function.Injective φ := φ.injective
    rcases eq_zero_or_eq_one_of_common_eigenvector
        ((map_ne_zero φ).2 hα₁) ((map_ne_zero φ).2 hβ₁) hv hA (by simpa using hB) with h0 | h1
    · exact Or.inl ((map_eq_zero φ).1 h0)
    · exact Or.inr (hφ (h1.trans (map_one φ).symm))
  -- at `t = 0, 1`: triangular with diagonal one
  have hdiag : ∀ a ∈ ({0, 1} : Set L), ((pairProd lL).map (eval a)) 1 0 = 0 ∧
      ((pairProd lL).map (eval a)) 0 0 = 1 ∧ ((pairProd lL).map (eval a)) 1 1 = 1 := by
    intro a ha
    rw [pairProd_eval]
    obtain ⟨h10, h00, h11⟩ := prod_upper (lL.map fun q ↦
        ((1 + q.1 • matE) * (1 + q.2 • matP a) : Matrix (Fin 2) (Fin 2) L)) (by
      intro M hM
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hM
      rw [(fac_entries _ _ _).2.2.1]
      rcases ha with rfl | rfl <;> simp)
    refine ⟨h10, ?_, ?_⟩
    · rw [h00, List.map_map]
      simp only [Function.comp_def, (fac_entries _ _ _).1, hlL, List.map_map, add_sub_cancel]
      rcases ha with rfl | rfl
      · simpa using hXL
      · simpa [List.prod_map_mul, hXL, hYL] using hXL
    · rw [h11, List.map_map]
      simp only [Function.comp_def, (fac_entries _ _ _).2.2.2, hlL, List.map_map]
      rcases ha with rfl | rfl
      · simpa using hYL
      · simp
  have hdiag' : ∀ a ∈ ({0, 1} : Set L), ((pairProd' lL).map (eval a)) 0 1 = 0 ∧
      ((pairProd' lL).map (eval a)) 0 0 = 1 ∧ ((pairProd' lL).map (eval a)) 1 1 = 1 := by
    intro a ha
    rw [pairProd'_eval]
    obtain ⟨h01, h00, h11⟩ := prod_lower (lL.map fun q ↦
        ((1 + q.1 • matE) * (1 + q.2 • matP' a) : Matrix (Fin 2) (Fin 2) L)) (by
      intro M hM
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hM
      rw [(fac'_entries _ _ _).2.1]
      rcases ha with rfl | rfl <;> simp)
    refine ⟨h01, ?_, ?_⟩
    · rw [h00, List.map_map]
      simp only [Function.comp_def, (fac'_entries _ _ _).1, hlL, List.map_map, add_sub_cancel]
      rcases ha with rfl | rfl
      · simpa using hXL
      · simpa [List.prod_map_mul, hXL, hYL] using hXL
    · rw [h11, List.map_map]
      simp only [Function.comp_def, (fac'_entries _ _ _).2.2.2, hlL, List.map_map]
      rcases ha with rfl | rfl
      · simpa using hYL
      · simp
  -- the off-diagonal entries do not vanish at `t = 0, 1`
  have noncomm : ∀ (P : Matrix (Fin 2) (Fin 2) L) (hP : P * P = P),
      rep χ ψ P hP w = 1 →
      (1 + ((χ p₁.1 : L) - 1) • matE) * (1 + ((ψ p₁.2 : L) - 1) • P) =
        (1 + ((ψ p₁.2 : L) - 1) • P) * (1 + ((χ p₁.1 : L) - 1) • matE) := by
    intro P hP h1
    obtain ⟨X, Y, hXY, hcl⟩ := exists_commutator_of_finite h (rep χ ψ P hP)
    have hmem : ∀ z, rep χ ψ P hP z ∈ Subgroup.closure {X, Y} := fun z ↦ hcl ▸ ⟨z, rfl⟩
    have := mul_comm_of_mem_closure_pair (hXY ▸ h1 : ⁅X, Y⁆ = 1)
      (hmem (CoprodI.of p₁.1)) (hmem (CoprodI.of p₁.2))
    simpa using congrArg Units.val this
  have h01 : ∀ a ∈ ({0, 1} : Set L), (pairProd lL 0 1).eval a ≠ 0 := by
    intro a ha h0
    obtain ⟨h10, h00, h11⟩ := hdiag a ha
    have hQ : (pairProd lL).map (eval a) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply]
    rw [hW a] at hQ
    exact noncomm_matP hα₁ hβ₁ ha (noncomm _ _ (Units.ext hQ))
  have h10 : ∀ a ∈ ({0, 1} : Set L), (pairProd' lL 1 0).eval a ≠ 0 := by
    intro a ha h0
    obtain ⟨h01, h00, h11⟩ := hdiag' a ha
    have hQ : (pairProd' lL).map (eval a) = 1 := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.one_apply]
    rw [hW' a] at hQ
    exact noncomm_matP' hα₁ hβ₁ ha (noncomm _ _ (Units.ext hQ))
  -- the product of the coefficients
  have hαβ : pairCoeff lL ≠ 0 := by
    apply List.prod_ne_zero
    intro h0
    obtain ⟨q, hq, hq0⟩ := List.mem_map.1 h0
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (by simpa [lL] using hq : q ∈ lL)
    rcases mul_eq_zero.1 hq0 with e | e
    · exact hχ p hp (Units.val_eq_one.1 (sub_eq_zero.1 e))
    · exact hψ p hp (Units.val_eq_one.1 (sub_eq_zero.1 e))
  rw [← hlen]
  refine length_le_two lL (by simpa [lL] using hl) hαβ hdet hs hroots ?_ h01 h10
  intro a ha
  exact ⟨(hdiag a ha).2.1, (hdiag a ha).2.2⟩


/-- Characters of two cyclic groups into one finite field, non-trivial on given finite sets. -/
lemma exists_characters {C₁ C₂ : Type*} [Group C₁] [Group C₂] {a : C₁} {b : C₂}
    (ha : ∀ x, x ∈ Subgroup.zpowers a) (hb : ∀ x, x ∈ Subgroup.zpowers b)
    (S₁ : Finset C₁) (S₂ : Finset C₂) (h₁ : ∀ z ∈ S₁, z ≠ 1) (h₂ : ∀ z ∈ S₂, z ≠ 1) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (n : ℕ) (χ : C₁ →* (GaloisField p n)ˣ)
      (ψ : C₂ →* (GaloisField p n)ˣ), (∀ z ∈ S₁, χ z ≠ 1) ∧ (∀ z ∈ S₂, ψ z ≠ 1) := by
  obtain ⟨D₁, hD₁, hDa, hD₁'⟩ := exists_order ha S₁ h₁
  obtain ⟨D₂, hD₂, hDb, hD₂'⟩ := exists_order hb S₂ h₂
  obtain ⟨p, hp, n, r, s, hr, hs⟩ := exists_galoisField D₁ D₂ hD₁ hD₂
  obtain ⟨χ, -, hχ⟩ := exists_character ha hDa hD₁' hr
  obtain ⟨ψ, -, hψ⟩ := exists_character hb hDb hD₂' hs
  exact ⟨p, hp, n, χ, ψ, hχ, hψ⟩

section Detect

variable {C : Bool → Type*} [∀ i, Group (C i)] {M : Type*} [CommGroup M]

/-- The homomorphism `C false ∗ C true → M` that is `χ` on `C false` and trivial on `C true`. -/
noncomputable def onFalse (χ : C false →* M) : CoprodI C →* M :=
  CoprodI.lift fun i ↦ Bool.rec (motive := fun i ↦ C i →* M) χ 1 i

/-- The homomorphism `C false ∗ C true → M` that is trivial on `C false` and `ψ` on `C true`. -/
noncomputable def onTrue (ψ : C true →* M) : CoprodI C →* M :=
  CoprodI.lift fun i ↦ Bool.rec (motive := fun i ↦ C i →* M) 1 ψ i

lemma onFalse_prod (χ : C false →* M) (l : List (C false × C true)) :
    onFalse χ (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod = χ (l.map Prod.fst).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp [onFalse] at ih ⊢; rw [ih]

lemma onTrue_prod (ψ : C true →* M) (l : List (C false × C true)) :
    onTrue ψ (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod = ψ (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp [onTrue] at ih ⊢; rw [ih]

end Detect


/-- **Rank-two lemma.** In `⟨a⟩ ∗ ⟨b⟩`, if `w ≠ 1` is the commutator of a generating pair in
every finite quotient, then `w` is conjugate to `⁅a ^ i, b ^ j⁆`. -/
theorem isConj_commutator_zpow (C : Bool → Type*) [∀ i, Group (C i)] (a : C false)
    (b : C true) (ha : Subgroup.zpowers a = ⊤) (hb : Subgroup.zpowers b = ⊤)
    (w : CoprodI C) (hw : w ≠ 1) (h : IsGeneratingCommutatorInEveryFiniteQuotient w) :
    ∃ i j : ℤ, IsConj w ⁅CoprodI.of a ^ i, CoprodI.of b ^ j⁆ := by
  classical
  have ha' : ∀ x, x ∈ Subgroup.zpowers a := fun x ↦ ha ▸ Subgroup.mem_top x
  have hb' : ∀ x, x ∈ Subgroup.zpowers b := fun x ↦ hb ▸ Subgroup.mem_top x
  rcases exists_isConj_alternating C w with ⟨x, hc⟩ | ⟨y, hc⟩ | ⟨l, hl, hne, hc⟩
  · -- `w` is conjugate into `C false`
    have h' := IsGeneratingCommutatorInEveryFiniteQuotient.of_isConj hc h
    by_cases hx : x = 1
    · subst hx; rw [map_one] at hc; exact absurd (isConj_one_left.1 hc) hw
    obtain ⟨p, _, n, χ, -, hχ, -⟩ := exists_characters ha' hb' {x} ∅ (by simpa using hx) (by simp)
    have := map_eq_one_of_commGroup h' (onFalse χ)
    simp [onFalse] at this
    exact absurd this (hχ x (by simp))
  · -- `w` is conjugate into `C true`
    have h' := IsGeneratingCommutatorInEveryFiniteQuotient.of_isConj hc h
    by_cases hy : y = 1
    · subst hy; rw [map_one] at hc; exact absurd (isConj_one_left.1 hc) hw
    obtain ⟨p, _, n, -, ψ, -, hψ⟩ := exists_characters ha' hb' ∅ {y} (by simp) (by simpa using hy)
    have := map_eq_one_of_commGroup h' (onTrue ψ)
    simp [onTrue] at this
    exact absurd this (hψ y (by simp))
  · -- `w` is conjugate to an alternating product
    have h' := IsGeneratingCommutatorInEveryFiniteQuotient.of_isConj hc h
    set X₀ := (l.map Prod.fst).prod
    set Y₀ := (l.map Prod.snd).prod
    obtain ⟨p, _, n, χ, ψ, hχ, hψ⟩ := exists_characters ha' hb'
      ((X₀ :: l.map Prod.fst).toFinset.filter (· ≠ 1))
      ((Y₀ :: l.map Prod.snd).toFinset.filter (· ≠ 1)) (by simp) (by simp)
    have hX₀ : X₀ = 1 := by
      by_contra hX
      have := map_eq_one_of_commGroup h' (onFalse χ)
      rw [onFalse_prod] at this
      exact hχ X₀ (by simp [hX]) this
    have hY₀ : Y₀ = 1 := by
      by_contra hY
      have := map_eq_one_of_commGroup h' (onTrue ψ)
      rw [onTrue_prod] at this
      exact hψ Y₀ (by simp [hY]) this
    have hχl : ∀ q ∈ l, χ q.1 ≠ 1 := fun q hq ↦
      hχ q.1 (by simp [(hne q hq).1]; exact Or.inr ⟨q.2, hq⟩)
    have hψl : ∀ q ∈ l, ψ q.2 ≠ 1 := fun q hq ↦
      hψ q.2 (by simp [(hne q hq).2]; exact Or.inr ⟨q.1, hq⟩)
    -- the splitting field of the trace polynomial
    set F := GaloisField p n
    set fF := trace (pairProd (l.map fun q ↦ ((χ q.1 : F) - 1, (ψ q.2 : F) - 1))) - 2
    set L := fF.SplittingField
    set φ := algebraMap F L
    set χL := (Units.map φ.toMonoidHom).comp χ
    set ψL := (Units.map φ.toMonoidHom).comp ψ
    have hinj : ∀ u : Fˣ, Units.map φ.toMonoidHom u = 1 → u = 1 := by
      intro u hu
      apply Units.ext
      apply φ.injective
      simpa using congrArg Units.val hu
    have hsL : (trace (pairProd (l.map fun q ↦ ((χL q.1 : L) - 1, (ψL q.2 : L) - 1))) - 2).Splits := by
      have e : (l.map fun q ↦ ((χL q.1 : L) - 1, (ψL q.2 : L) - 1)) =
          (l.map fun q ↦ ((χ q.1 : F) - 1, (ψ q.2 : F) - 1)).map fun q ↦ (φ q.1, φ q.2) := by
        simp [χL, ψL, List.map_map, Function.comp_def]
      have hmt : ∀ M : Matrix (Fin 2) (Fin 2) F[X],
          trace (M.map (Polynomial.map φ)) = (trace M).map φ :=
        fun M ↦ (AddMonoidHom.map_trace (mapRingHom φ) M).symm
      rw [e, pairProd_map, hmt]
      have := SplittingField.splits fF
      simpa [fF, Polynomial.map_sub] using this
    have hlen := length_le_two_of_field χL ψL l hl
      (fun q hq e ↦ hχl q hq (hinj _ e)) (fun q hq e ↦ hψl q hq (hinj _ e))
      (by rw [show (l.map Prod.fst).prod = 1 from hX₀, map_one])
      (by rw [show (l.map Prod.snd).prod = 1 from hY₀, map_one]) hsL h'
    -- the cases `k = 1, 2`
    have hX₁ : (l.map Prod.fst).prod = 1 := hX₀
    have hY₁ : (l.map Prod.snd).prod = 1 := hY₀
    clear_value X₀ Y₀
    match l, hl, hne, hc, hX₁, hY₁, hlen with
    | [q], _, hne, _, hX₀, _, _ =>
      exact absurd (by simpa using hX₀) (hne q (by simp)).1
    | [q, q'], _, _, hc, hX₀, hY₀, _ =>
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (ha' q.1)
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hb' q.2)
      have e₁ : q'.1 = q.1⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using hX₀)
      have e₂ : q'.2 = q.2⁻¹ := eq_inv_of_mul_eq_one_right (by simpa using hY₀)
      refine ⟨i, j, ?_⟩
      convert hc using 1
      simp [e₁, e₂, ← hi, ← hj, commutatorElement_def, map_zpow, mul_assoc]
    | _ :: _ :: _ :: _, _, _, _, _, _, hlen => simp at hlen

end MeiriCommutators

end

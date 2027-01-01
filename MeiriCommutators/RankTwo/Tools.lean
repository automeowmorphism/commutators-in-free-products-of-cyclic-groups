module

public import MeiriCommutators.RankTwo.Representations
public import MeiriCommutators.RankTwo.CyclicReduction

/-!
# Tools for the rank-two lemma
-/

@[expose] public section

open Matrix Polynomial
open scoped commutatorElement

namespace MeiriCommutators

section Triangular

variable {K : Type*} [CommRing K]

/-- A product of upper triangular `2 × 2` matrices is upper triangular, with the products of the
diagonals on its diagonal. -/
lemma prod_upper (l : List (Matrix (Fin 2) (Fin 2) K)) (h : ∀ M ∈ l, M 1 0 = 0) :
    l.prod 1 0 = 0 ∧ l.prod 0 0 = (l.map (· 0 0)).prod ∧ l.prod 1 1 = (l.map (· 1 1)).prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun N hN ↦ h N (List.mem_cons_of_mem _ hN)
    have hM := h M List.mem_cons_self
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, hM]

/-- The lower triangular version of `prod_upper`. -/
lemma prod_lower (l : List (Matrix (Fin 2) (Fin 2) K)) (h : ∀ M ∈ l, M 0 1 = 0) :
    l.prod 0 1 = 0 ∧ l.prod 0 0 = (l.map (· 0 0)).prod ∧ l.prod 1 1 = (l.map (· 1 1)).prod := by
  induction l with
  | nil => simp
  | cons M l ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun N hN ↦ h N (List.mem_cons_of_mem _ hN)
    have hM := h M List.mem_cons_self
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, hM]

end Triangular

section Conj

open Monoid

/-- `(★)` is invariant under conjugation. -/
lemma IsGeneratingCommutatorInEveryFiniteQuotient.of_isConj {J : Type*} [Group J] {w w' : J}
    (hc : IsConj w w') (h : IsGeneratingCommutatorInEveryFiniteQuotient w) :
    IsGeneratingCommutatorInEveryFiniteQuotient w' := by
  intro N _ _
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  obtain ⟨x, y, hw, hxy⟩ := h N
  refine ⟨(c : J ⧸ N) * x * (c : J ⧸ N)⁻¹, (c : J ⧸ N) * y * (c : J ⧸ N)⁻¹, ?_, ?_⟩
  · simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hw, commutatorElement_def]
    group
  · have e : ({(c : J ⧸ N) * x * (c : J ⧸ N)⁻¹, (c : J ⧸ N) * y * (c : J ⧸ N)⁻¹} : Set (J ⧸ N)) =
        (MulAut.conj (c : J ⧸ N)).toMonoidHom '' {x, y} := by
      simp [Set.image_pair]
    rw [e, ← MonoidHom.map_closure, hxy, Subgroup.map_top_of_surjective]
    exact (MulAut.conj (c : J ⧸ N)).surjective

end Conj

section Characters

/-- In a cyclic group with generator `a`, for finitely many non-trivial elements there is an
order `D ∣ orderOf a` that divides none of their exponents. -/
lemma exists_order {C : Type*} [Group C] {a : C} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    (S : Finset C) (hS : ∀ z ∈ S, z ≠ 1) :
    ∃ D : ℕ, 0 < D ∧ D ∣ orderOf a ∧ ∀ z ∈ S, ∀ n : ℤ, a ^ n = z → ¬ (D : ℤ) ∣ n := by
  classical
  by_cases h0 : orderOf a = 0
  · have hinj : Function.Injective fun n : ℤ ↦ a ^ n :=
      injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h0)
    choose e he using fun z : C ↦ Subgroup.mem_zpowers_iff.1 (ha z)
    refine ⟨S.sup (fun z ↦ (e z).natAbs) + 1, by omega, by simp [h0], fun z hz n hn hd ↦ ?_⟩
    have hn' : n = e z := hinj (hn.trans (he z).symm)
    have hle : (e z).natAbs ≤ S.sup (fun z ↦ (e z).natAbs) := Finset.le_sup (f := fun z ↦ (e z).natAbs) hz
    have h0' : n = 0 := by
      rw [hn'] at hd ⊢
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simp; omega)
    exact hS z hz (by rw [← hn, h0', zpow_zero])
  · refine ⟨orderOf a, Nat.pos_of_ne_zero h0, dvd_rfl, fun z hz n hn hd ↦ hS z hz ?_⟩
    rw [← hn]
    exact orderOf_dvd_iff_zpow_eq_one.1 hd

/-- A character of a cyclic group sending the generator to `r`, non-trivial on a given finite
set. -/
lemma exists_character {C M : Type*} [Group C] [Group M] {a : C}
    (ha : ∀ x, x ∈ Subgroup.zpowers a) {S : Finset C} {D : ℕ} (hDa : D ∣ orderOf a)
    (hD : ∀ z ∈ S, ∀ n : ℤ, a ^ n = z → ¬ (D : ℤ) ∣ n) {r : M} (hr : orderOf r = D) :
    ∃ χ : C →* M, χ a = r ∧ ∀ z ∈ S, χ z ≠ 1 := by
  refine ⟨monoidHomOfForallMemZpowers ha (g' := r) (hr ▸ hDa),
    monoidHomOfForallMemZpowers_apply_gen ha _, fun z hz h1 ↦ ?_⟩
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (ha z)
  rw [← hn, map_zpow, monoidHomOfForallMemZpowers_apply_gen] at h1
  exact hD z hz n hn (hr ▸ orderOf_dvd_iff_zpow_eq_one.2 h1)

/-- There is a finite field with units of any two given positive orders. -/
lemma exists_galoisField (D₁ D₂ : ℕ) (h₁ : 0 < D₁) (h₂ : 0 < D₂) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (n : ℕ) (r s : (GaloisField p n)ˣ),
      orderOf r = D₁ ∧ orderOf s = D₂ := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (D₁ * D₂ + 1)
  have : Fact p.Prime := ⟨hp⟩
  set M := D₁ * D₂
  have hM : 0 < M := Nat.mul_pos h₁ h₂
  have hcop : Nat.Coprime p M := Nat.coprime_of_lt_prime hM.ne' (by omega) hp
  set n := Nat.totient M
  have hn : n ≠ 0 := (Nat.totient_pos.2 hM).ne'
  have hcard : Nat.card (GaloisField p n)ˣ = p ^ n - 1 := by
    rw [Nat.card_units, GaloisField.card p n hn]
  have hdvd : M ∣ Nat.card (GaloisField p n)ˣ := by
    rw [hcard]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.pos)).1 (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField p n)ˣ)
  have hg0 : orderOf g ≠ 0 := by rw [hg]; exact Nat.card_pos.ne'
  refine ⟨p, this, n, g ^ (orderOf g / D₁), g ^ (orderOf g / D₂), ?_, ?_⟩
  · exact orderOf_pow_orderOf_div hg0 (hg ▸ (Dvd.intro _ rfl).trans hdvd)
  · exact orderOf_pow_orderOf_div hg0 (hg ▸ (Dvd.intro_left _ rfl).trans hdvd)

end Characters

section Helpers

/-- If `⁅X, Y⁆ = 1`, any two elements of the subgroup generated by `X` and `Y` commute. -/
lemma mul_comm_of_mem_closure_pair {G : Type*} [Group G] {X Y Z₁ Z₂ : G} (h : ⁅X, Y⁆ = 1)
    (h₁ : Z₁ ∈ Subgroup.closure {X, Y}) (h₂ : Z₂ ∈ Subgroup.closure {X, Y}) :
    Z₁ * Z₂ = Z₂ * Z₁ := by
  have hXY : X * Y = Y * X := (commutatorElement_eq_one_iff_mul_comm).1 h
  have hs : ({X, Y} : Set G) ⊆ Subgroup.centralizer {X, Y} := by
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro k hk
    rcases hg with rfl | rfl <;> rcases hk with rfl | rfl <;>
      first | rfl | exact hXY | exact hXY.symm
  have h₁' : Z₁ ∈ Subgroup.centralizer {X, Y} := (Subgroup.closure_le _).2 hs h₁
  have h₂' := Subgroup.closure_le_centralizer_centralizer _ h₂
  exact Subgroup.mem_centralizer_iff.1 h₂' Z₁ h₁'

/-- Under `(★)`, `w` dies in every finite abelian image. -/
lemma map_eq_one_of_commGroup {J M : Type*} [Group J] [CommGroup M] [Finite M] {w : J}
    (h : IsGeneratingCommutatorInEveryFiniteQuotient w) (δ : J →* M) : δ w = 1 := by
  obtain ⟨X, Y, hw, -⟩ := exists_commutator_of_finite h δ
  rw [hw, commutatorElement_eq_one_iff_mul_comm, mul_comm]

end Helpers

section Map

variable {F L : Type*} [Field F] [Field L] (φ : F →+* L)

lemma pairProd_map (l : List (F × F)) :
    pairProd (l.map fun p ↦ (φ p.1, φ p.2)) = (pairProd l).map (Polynomial.map φ) := by
  induction l with
  | nil => simp [pairProd, Matrix.map_one]
  | cons p l ih =>
    rw [List.map_cons, pairProd_cons, pairProd_cons, ih]
    have e : (matA p.1 * matB p.2 * pairProd l).map (Polynomial.map φ) =
        ((matA p.1).map (mapRingHom φ) * (matB p.2).map (mapRingHom φ)) *
          (pairProd l).map (mapRingHom φ) := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl
    rw [e]
    congr 2
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matA]
    · refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [matB]

end Map

section Det

variable {F : Type*} [Field F]

lemma det_pairProd (l : List (F × F)) :
    (pairProd l).det = C (l.map fun p ↦ (1 + p.1) * (1 + p.2)).prod := by
  induction l with
  | nil => simp [pairProd]
  | cons p l ih =>
    have hA : (matA p.1).det = C (1 + p.1) := by
      rw [matA, det_fin_two_of]; simp
    have hB : (matB p.2).det = C (1 + p.2) := by
      rw [matB, det_fin_two_of, C_add, C_1]; ring
    rw [pairProd_cons, det_mul, det_mul, ih, hA, hB, List.map_cons, List.prod_cons, C_mul, C_mul]

end Det

section Noncomm

variable {K : Type*} [Field K] {α β : K}

lemma noncomm_matP (hα : α ≠ 0) (hβ : β ≠ 0) {t : K} (ht : t = 0 ∨ t = 1) :
    (1 + α • matE) * (1 + β • matP t) ≠ (1 + β • matP t) * (1 + α • matE) := by
  intro h
  have := congrFun (congrFun h 0) 1
  rcases ht with rfl | rfl <;>
    simp [matE, matP, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this <;>
    exact mul_ne_zero hα hβ (by linear_combination this)
    
lemma noncomm_matP' (hα : α ≠ 0) (hβ : β ≠ 0) {t : K} (ht : t = 0 ∨ t = 1) :
    (1 + α • matE) * (1 + β • matP' t) ≠ (1 + β • matP' t) * (1 + α • matE) := by
  intro h
  have := congrFun (congrFun h 1) 0
  rcases ht with rfl | rfl <;>
    simp [matE, matP', Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this <;>
    exact mul_ne_zero hα hβ (by linear_combination -this)

end Noncomm

end MeiriCommutators

end

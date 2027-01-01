module

public import MeiriCommutators.RankTwo.Lemma

/-!
# Finite free products of cyclic groups
-/

@[expose] public section

open scoped commutatorElement
open Monoid

namespace MeiriCommutators

/-- An element conjugate to a commutator is a commutator. -/
lemma exists_commutator_of_isConj {G : Type*} [Group G] {w x y : G} (h : IsConj w ⁅x, y⁆) :
    ∃ x' y' : G, w = ⁅x', y'⁆ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine ⟨c⁻¹ * x * c, c⁻¹ * y * c, ?_⟩
  have e : w = c⁻¹ * ⁅x, y⁆ * c := by rw [← hc]; group
  rw [e, commutatorElement_def, commutatorElement_def]
  group

/-- The affine maps `x ↦ u • x + t` with `u` a unit and `t ∈ W`. -/
def scalarAffine {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (W : Submodule F V) :
    Subgroup (V ≃ᵃ[F] V) where
  carrier := {g | ∃ u : Fˣ, ∃ t ∈ W, ∀ x, g x = (u : F) • x + t}
  one_mem' := ⟨1, 0, W.zero_mem, by simp⟩
  mul_mem' := by
    rintro g h ⟨u, t, ht, hg⟩ ⟨v, s, hs, hh⟩
    refine ⟨u * v, (u : F) • s + t, W.add_mem (W.smul_mem _ hs) ht, fun x ↦ ?_⟩
    rw [AffineEquiv.coe_mul, Function.comp_apply, hh, hg, smul_add, smul_smul, Units.val_mul,
      add_assoc]
  inv_mem' := by
    rintro g ⟨u, t, ht, hg⟩
    refine ⟨u⁻¹, -((u⁻¹ : Fˣ) : F) • t, W.smul_mem _ ht, fun x ↦ ?_⟩
    apply g.injective
    change g (g.symm x) = _
    rw [g.apply_symm_apply, hg, smul_add, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, neg_smul, smul_neg, smul_smul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_smul, neg_add_cancel_right]

/-- At most two factors are non-trivial. -/
lemma card_le_two {κ : Type*} [Finite κ] {D : κ → Type*} [∀ k, Group (D k)] {a : ∀ k, D k}
    (ha : ∀ k x, x ∈ Subgroup.zpowers (a k)) {w : CoprodI D}
    (h : IsGeneratingCommutatorInEveryFiniteQuotient w) (S : Finset κ) (hS : ∀ k ∈ S, a k ≠ 1) :
    S.card ≤ 2 := by
  classical
  cases nonempty_fintype κ
  let d : κ → ℕ := fun k ↦ if orderOf (a k) = 0 then 2 else orderOf (a k)
  have hd0 : ∀ k, 0 < d k := fun k ↦ by
    dsimp only [d]
    split_ifs with h0
    · omega
    · exact Nat.pos_of_ne_zero h0
  have hda : ∀ k, d k ∣ orderOf (a k) := fun k ↦ by
    dsimp only [d]
    split_ifs with h0
    · simp [h0]
    · rfl
  obtain ⟨p, _, n, g, -, hg, -⟩ := exists_galoisField (∏ k, d k) 1
    (Finset.prod_pos fun k _ ↦ hd0 k) one_pos
  set F := GaloisField p n
  have hg0 : orderOf g ≠ 0 := by rw [hg]; exact (Finset.prod_pos fun k _ ↦ hd0 k).ne'
  have hr : ∀ k, orderOf (g ^ (orderOf g / d k)) = d k := fun k ↦
    orderOf_pow_orderOf_div hg0 (hg ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ k))
  choose χ hχ using fun k ↦ exists_character (ha k) (S := ∅) (hda k) (by simp) (hr k)
  let c : κ → κ → F := fun k ↦ Pi.single k 1
  let ρ : CoprodI D →* (κ → F) ≃ᵃ[F] (κ → F) :=
    CoprodI.lift fun k ↦ (AffineEquiv.homothetyUnitsMulHom (c k)).comp (χ k)
  have : Finite ((κ → F) ≃ᵃ[F] (κ → F)) :=
    Finite.of_injective (fun e : (κ → F) ≃ᵃ[F] (κ → F) ↦ (e : (κ → F) → κ → F))
      fun _ _ he ↦ AffineEquiv.ext (congrFun he)
  have hρ : ∀ k (x : D k) (y : κ → F), ρ (CoprodI.of x) y = ((χ k x : Fˣ) : F) • y +
      (c k - ((χ k x : Fˣ) : F) • c k) := fun k x y ↦ by
    simp only [ρ, CoprodI.lift_of, MonoidHom.comp_apply,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub,
      vadd_eq_add, smul_sub]
    abel
  have hrange : ρ.range ≤ scalarAffine ⊤ :=
    CoprodI.lift_range_le _ _ fun k ↦ by
      rintro _ ⟨x, rfl⟩
      exact ⟨χ k x, _, Submodule.mem_top, fun y ↦ by
        rw [← hρ k x y]; simp [ρ]⟩
  obtain ⟨X, Y, -, hXY⟩ := exists_commutator_of_finite h ρ
  let W := Submodule.span F (Set.range ![X 0, Y 0])
  have hmem : ∀ Z ∈ ({X, Y} : Set _), Z ∈ scalarAffine W := by
    rintro Z hZ
    have hZr : Z ∈ ρ.range := hXY ▸ Subgroup.subset_closure hZ
    obtain ⟨u, t, -, hu⟩ := hrange hZr
    have ht : Z 0 = t := by simpa using hu 0
    refine ⟨u, t, ?_, hu⟩
    rw [← ht]
    apply Submodule.subset_span
    rcases hZ with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hle : ρ.range ≤ scalarAffine W := hXY ▸ (Subgroup.closure_le _).2 hmem
  have hc : ∀ k ∈ S, c k ∈ W := fun k hk ↦ by
    obtain ⟨u, t, ht, hu⟩ := hle ⟨CoprodI.of (a k), rfl⟩
    have e := (hu 0).symm.trans (hρ k (a k) 0)
    rw [smul_zero, zero_add, smul_zero, zero_add, (hχ k).1] at e
    have hr1 : g ^ (orderOf g / d k) ≠ 1 := fun h1 ↦ by
      have hdk : d k = 1 := by rw [← hr k, h1, orderOf_one]
      by_cases h0 : orderOf (a k) = 0
      · rw [show d k = 2 from ite_eq_left h0] at hdk
        omega
      · rw [show d k = orderOf (a k) from ite_eq_right h0] at hdk
        exact hS k hk (orderOf_eq_one_iff.1 hdk)
    have hne : (1 : F) - ((g ^ (orderOf g / d k) : Fˣ) : F) ≠ 0 :=
      sub_ne_zero.2 fun h1 ↦ hr1 (Units.val_eq_one.1 h1.symm)
    refine (Submodule.smul_mem_iff W hne).1 ?_
    rw [sub_smul, one_smul, ← e]
    exact ht
  have hli : LinearIndependent F (fun k : S ↦ c k) := by
    convert (Pi.basisFun F κ).linearIndependent.comp _ Subtype.val_injective using 1
    funext k
    simp [c]
  have h1 := finrank_span_eq_card hli
  have h2 : Module.finrank F (Submodule.span F (Set.range fun k : S ↦ c k)) ≤ Module.finrank F W :=
    Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hc k k.2))
  have h3 := finrank_range_le_card (R := F) ![X 0, Y 0]
  simp only [Fintype.card_coe, Fintype.card_fin] at h1 h3
  exact h1 ▸ h2.trans h3

/-- If every factor but `D k₀` is trivial, `(★)` forces `w = 1`. -/
lemma eq_one_of_forall_ne {κ : Type*} {D : κ → Type*} [∀ k, Group (D k)] (k₀ : κ)
    (hD : ∀ k ≠ k₀, ∀ x : D k, x = 1) {a : D k₀} (ha : ∀ x, x ∈ Subgroup.zpowers a)
    {w : CoprodI D} (h : IsGeneratingCommutatorInEveryFiniteQuotient w) : w = 1 := by
  classical
  have key : ∀ g : CoprodI D, ∃ x : D k₀, g = CoprodI.of x := fun g ↦ by
    induction g using CoprodI.induction_on with
    | one => exact ⟨1, (map_one _).symm⟩
    | of k x =>
      by_cases hk : k = k₀
      · subst hk
        exact ⟨x, rfl⟩
      · exact ⟨1, by rw [hD k hk x, map_one, map_one]⟩
    | mul x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' * y', (map_mul _ _ _).symm⟩
  obtain ⟨x, rfl⟩ := key w
  by_contra hx
  have hx1 : x ≠ 1 := fun h1 ↦ hx (by rw [h1, map_one])
  obtain ⟨d, hd, hda, hdS⟩ := exists_order ha {x} (by simpa using hx1)
  obtain ⟨p, _, n, r, -, hr, -⟩ := exists_galoisField d 1 hd one_pos
  obtain ⟨χ, -, hχ⟩ := exists_character ha hda hdS hr
  have := map_eq_one_of_commGroup h
    (CoprodI.lift (Function.update (fun k ↦ (1 : D k →* (GaloisField p n)ˣ)) k₀ χ))
  rw [CoprodI.lift_of, Function.update_self] at this
  exact hχ x (Finset.mem_singleton_self x) this

/-- If every factor other than `D (i false)` and `D (i true)` is trivial, `(★)` makes `w` a
commutator. -/
lemma commutator_of_pair {κ : Type*} {D : κ → Type*} [∀ k, Group (D k)] (i : Bool → κ)
    (hi : i false ≠ i true) (hD : ∀ k, k ≠ i false → k ≠ i true → ∀ x : D k, x = 1)
    {a : ∀ k, D k} (ha : ∀ k x, x ∈ Subgroup.zpowers (a k)) {w : CoprodI D} (hw : w ≠ 1)
    (h : IsGeneratingCommutatorInEveryFiniteQuotient w) : ∃ x y : CoprodI D, w = ⁅x, y⁆ := by
  classical
  let σ : CoprodI (fun b ↦ D (i b)) →* CoprodI D := CoprodI.lift fun b ↦ CoprodI.of
  let π : CoprodI D →* CoprodI (fun b ↦ D (i b)) := CoprodI.lift
    (Function.update (Function.update (fun k ↦ (1 : D k →* CoprodI (fun b ↦ D (i b))))
      (i false) (CoprodI.of (M := fun b ↦ D (i b)) (i := false))) (i true)
      (CoprodI.of (M := fun b ↦ D (i b)) (i := true)))
  have hπf : ∀ x : D (i false), π (CoprodI.of x) = CoprodI.of (i := false) x := fun x ↦ by
    simp only [π, CoprodI.lift_of, Function.update_of_ne hi, Function.update_self]
  have hπt : ∀ x : D (i true), π (CoprodI.of x) = CoprodI.of (i := true) x := fun x ↦ by
    simp only [π, CoprodI.lift_of, Function.update_self]
  have hσπ : ∀ g, σ (π g) = g := by
    suffices σ.comp π = MonoidHom.id _ from fun g ↦ DFunLike.congr_fun this g
    refine CoprodI.ext_hom _ _ fun k ↦ MonoidHom.ext fun x ↦ ?_
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    by_cases ht : k = i true
    · subst ht
      rw [hπt]
      exact CoprodI.lift_of _ _
    by_cases hf : k = i false
    · subst hf
      rw [hπf]
      exact CoprodI.lift_of _ _
    rw [hD k hf ht x, map_one, map_one, map_one]
  have hπ : Function.Surjective π := fun g ↦ by
    induction g using CoprodI.induction_on with
    | one => exact ⟨1, map_one π⟩
    | of b y =>
      cases b
      exacts [⟨_, hπf y⟩, ⟨_, hπt y⟩]
    | mul x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' * y', map_mul π _ _⟩
  have h' : IsGeneratingCommutatorInEveryFiniteQuotient (π w) := by
    intro N _ _
    obtain ⟨X, Y, hXY, hcl⟩ := exists_commutator_of_finite h ((QuotientGroup.mk' N).comp π)
    exact ⟨X, Y, hXY, hcl.trans
      (MonoidHom.range_eq_top.2 ((QuotientGroup.mk'_surjective N).comp hπ))⟩
  have hπw : π w ≠ 1 := fun h1 ↦ hw (by rw [← hσπ w, h1, map_one])
  obtain ⟨m, n, hc⟩ := isConj_commutator_zpow (fun b ↦ D (i b)) (a (i false)) (a (i true))
    ((Subgroup.eq_top_iff' _).2 (ha _)) ((Subgroup.eq_top_iff' _).2 (ha _)) (π w) hπw h'
  have hc' := σ.map_isConj hc
  rw [hσπ, map_commutatorElement] at hc'
  exact exists_commutator_of_isConj hc'

/-- In a free product of finitely many cyclic groups, an element that is the commutator of a
generating pair in every finite quotient is a commutator. -/
theorem commutator_of_generating {κ : Type*} [Finite κ] (D : κ → Type*) [∀ k, Group (D k)]
    [∀ k, IsCyclic (D k)] (w : CoprodI D) (h : IsGeneratingCommutatorInEveryFiniteQuotient w) :
    ∃ x y : CoprodI D, w = ⁅x, y⁆ := by
  classical
  by_cases hw : w = 1
  · exact ⟨1, 1, by rw [hw, commutatorElement_one_left]⟩
  cases nonempty_fintype κ
  choose a ha using fun k ↦ IsCyclic.exists_generator (α := D k)
  have htriv : ∀ k, a k = 1 → ∀ x : D k, x = 1 := fun k hk x ↦ by
    simpa [hk] using ha k x
  set T := Finset.univ.filter fun k ↦ a k ≠ 1 with hT
  have hmem : ∀ k, k ∉ T → ∀ x : D k, x = 1 := fun k hk ↦ htriv k (by simpa [hT] using hk)
  obtain h0 | h1 | h2 : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by
    have := card_le_two ha h T (by simp [hT])
    omega
  · refine absurd ?_ hw
    clear h hw
    induction w using CoprodI.induction_on with
    | one => rfl
    | of k x => rw [hmem k (by simp [Finset.card_eq_zero.1 h0]) x, map_one]
    | mul x y hx hy => rw [hx, hy, one_mul]
  · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.1 h1
    exact absurd (eq_one_of_forall_ne k₀ (fun k hk ↦ hmem k (by simpa [hk₀] using hk)) (ha k₀) h)
      hw
  · obtain ⟨i₀, i₁, hne, hi⟩ := Finset.card_eq_two.1 h2
    exact commutator_of_pair (fun b ↦ bif b then i₁ else i₀) hne
      (fun k h₀ h₁ ↦ hmem k (by simpa [hi] using ⟨h₀, h₁⟩)) ha hw h

end MeiriCommutators

end

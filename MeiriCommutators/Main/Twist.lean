module

public import Mathlib

/-!
# Twisted actions of free products
-/

@[expose] public section

open Monoid

namespace MeiriCommutators

section Twist
variable {G Ω Q : Type*} [Group G] [MulAction G Ω] [Group Q]

/-- The permutation `(ω, a) ↦ (g • ω, ℓ ω * a)` of `Ω × Q`. -/
def twist (g : G) (ℓ : Ω → Q) : Equiv.Perm (Ω × Q) where
  toFun p := (g • p.1, ℓ p.1 * p.2)
  invFun p := (g⁻¹ • p.1, (ℓ (g⁻¹ • p.1))⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The `Q`-part of `twist g ℓ ^ n`. -/
def cocycle (g : G) (ℓ : Ω → Q) : ℕ → Ω → Q
  | 0, _ => 1
  | n + 1, ω => ℓ (g ^ n • ω) * cocycle g ℓ n ω
end Twist

section Lemmas
variable {G Ω Q : Type*} [Group G] [MulAction G Ω] [Group Q]

@[simp]
theorem twist_apply (g : G) (ℓ : Ω → Q) (ω : Ω) (a : Q) :
    twist g ℓ (ω, a) = (g • ω, ℓ ω * a) := rfl

theorem twist_pow_apply (g : G) (ℓ : Ω → Q) (n : ℕ) (ω : Ω) (a : Q) :
    (twist g ℓ ^ n) (ω, a) = (g ^ n • ω, cocycle g ℓ n ω * a) := by
  induction n with
  | zero => simp [cocycle]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [cocycle, pow_succ', mul_smul, mul_assoc]

theorem cocycle_add (g : G) (ℓ : Ω → Q) (m n : ℕ) (ω : Ω) :
    cocycle g ℓ (m + n) ω = cocycle g ℓ m (g ^ n • ω) * cocycle g ℓ n ω := by
  induction m with
  | zero => simp [cocycle]
  | succ m ih => rw [Nat.add_right_comm]; simp [cocycle, ih, pow_add, mul_smul, mul_assoc]

theorem twist_mul (g k : G) (f f' : Ω → Q) :
    twist g f * twist k f' = twist (g * k) (fun ω ↦ f (k • ω) * f' ω) := by
  ext ⟨ω, a⟩ <;> simp [mul_smul, mul_assoc]

theorem twist_inv (g : G) (f : Ω → Q) :
    (twist g f)⁻¹ = twist g⁻¹ (fun ω ↦ (f (g⁻¹ • ω))⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext ⟨ω, a⟩ <;> simp [twist_mul]

theorem twist_one : twist (1 : G) (fun _ : Ω ↦ (1 : Q)) = 1 := by
  ext ⟨ω, a⟩ <;> simp

variable (G Ω Q) in
/-- The pairs `(g, twist g f)`. -/
def twistSubgroup : Subgroup (G × Equiv.Perm (Ω × Q)) where
  carrier := {p | ∃ f, p.2 = twist p.1 f}
  one_mem' := ⟨fun _ ↦ 1, twist_one.symm⟩
  mul_mem' := by
    rintro p q ⟨f, hf⟩ ⟨f', hf'⟩
    exact ⟨_, by rw [Prod.snd_mul, Prod.fst_mul, hf, hf', twist_mul]⟩
  inv_mem' := by
    rintro p ⟨f, hf⟩
    exact ⟨_, by rw [Prod.snd_inv, Prod.fst_inv, hf, twist_inv]⟩

end Lemmas

theorem exists_twistedAction {ι : Type*} {C : ι → Type*} [∀ i, Group (C i)] (c : ∀ i, C i)
    (hc : ∀ i (x : C i), x ∈ Subgroup.zpowers (c i))
    {Ω Q : Type*} [MulAction (CoprodI C) Ω] [Group Q] (ℓ : ι → Ω → Q)
    (hℓ : ∀ i, twist (CoprodI.of (c i)) (ℓ i) ^ orderOf (c i) = 1) :
    ∃ Φ : CoprodI C →* Equiv.Perm (Ω × Q),
      (∀ i ω a, Φ (CoprodI.of (c i)) (ω, a) = (CoprodI.of (c i) • ω, ℓ i ω * a)) ∧
      ∀ h ω a, Φ h (ω, a) = (h • ω, (Φ h (ω, 1)).2 * a) := by
  set Φ : CoprodI C →* Equiv.Perm (Ω × Q) := CoprodI.lift fun i ↦
    monoidHomOfForallMemZpowers (hc i) (g' := twist (CoprodI.of (c i)) (ℓ i))
      (orderOf_dvd_of_pow_eq_one (hℓ i)) with hΦ
  have gen (i : ι) : Φ (CoprodI.of (c i)) = twist (CoprodI.of (c i)) (ℓ i) := by
    rw [hΦ, CoprodI.lift_of, monoidHomOfForallMemZpowers_apply_gen]
  have key (h : CoprodI C) : (h, Φ h) ∈ twistSubgroup (CoprodI C) Ω Q := by
    induction h using CoprodI.induction_on with
    | one => exact ⟨fun _ ↦ 1, by simp [twist_one]⟩
    | of i x =>
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc i x)
      have := (twistSubgroup (CoprodI C) Ω Q).zpow_mem
        (x := (CoprodI.of (c i), Φ (CoprodI.of (c i)))) ⟨ℓ i, gen i⟩ n
      convert this using 1
      exact Prod.ext (by simp) (by simp)
    | mul x y hx hy =>
      simpa using (twistSubgroup (CoprodI C) Ω Q).mul_mem hx hy
  refine ⟨Φ, fun i ω a ↦ by rw [gen, twist_apply], fun h ω a ↦ ?_⟩
  obtain ⟨f, hf⟩ := key h
  simp only at hf
  simp [hf]

/-- A genLetter: a generator or its inverse. -/
def genLetter {ι : Type*} {C : ι → Type*} [∀ i, Group (C i)] (c : ∀ i, C i) (p : ι × Bool) :
    CoprodI C :=
  if p.2 then CoprodI.of (c p.1) else (CoprodI.of (c p.1))⁻¹

theorem exists_word {ι : Type*} {C : ι → Type*} [∀ i, Group (C i)] (c : ∀ i, C i)
    (hc : ∀ i (x : C i), x ∈ Subgroup.zpowers (c i)) (g : CoprodI C) :
    ∃ w : List (ι × Bool), g = (w.map (genLetter c)).prod := by
  induction g using CoprodI.induction_on with
  | one => exact ⟨[], rfl⟩
  | of i x =>
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hc i x)
    cases n with
    | ofNat k => exact ⟨List.replicate k (i, true), by simp [genLetter, List.map_replicate]⟩
    | negSucc k =>
      exact ⟨List.replicate (k + 1) (i, false), by
        simp [genLetter, List.map_replicate, zpow_negSucc, inv_pow]⟩
  | mul x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by simp⟩

end MeiriCommutators

end

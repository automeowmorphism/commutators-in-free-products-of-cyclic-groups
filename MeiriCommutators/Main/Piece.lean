module

public import MeiriCommutators.Main.Twist

/-!
# The reduction to a finite free product

The coset graph of `K` near the path of a word, its Schreier elements, and the twisted action
that extends homomorphisms from the finite free product `J`.
-/

@[expose] public section

open Monoid MulAction

universe u v

namespace MeiriCommutators.Piece

open MeiriCommutators (genLetter)

section Parent

variable {α : Type*}

/-- Points reachable from `r` in exactly `n` steps. -/
def ReachIn (Adj : α → α → Prop) (r : α) : ℕ → α → Prop
  | 0, q => q = r
  | n + 1, q => ∃ q', ReachIn Adj r n q' ∧ Adj q' q

lemma exists_reachIn {Adj : α → α → Prop} {r q : α} (h : Relation.ReflTransGen Adj r q) :
    ∃ n, ReachIn Adj r n q := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hab ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, hab⟩

lemma reflTransGen_of_reachIn {Adj : α → α → Prop} {r : α} :
    ∀ {n q}, ReachIn Adj r n q → Relation.ReflTransGen Adj r q
  | 0, q, h => by cases h; exact .refl
  | n + 1, q, ⟨q', h, hq⟩ => (reflTransGen_of_reachIn h).tail hq

/-- Every point reachable from `r`, other than `r`, has a reachable neighbour strictly closer
to `r`. -/
lemma exists_depth_parent (Adj : α → α → Prop) (r : α) :
    ∃ (depth : α → ℕ) (par : α → α), ∀ q, Relation.ReflTransGen Adj r q → q ≠ r →
      Adj (par q) q ∧ Relation.ReflTransGen Adj r (par q) ∧ depth (par q) < depth q := by
  classical
  let depth : α → ℕ := fun q ↦
    if h : ∃ n, ReachIn Adj r n q then Nat.find h else 0
  have key : ∀ q, Relation.ReflTransGen Adj r q → q ≠ r →
      ∃ q', Adj q' q ∧ Relation.ReflTransGen Adj r q' ∧ depth q' < depth q := by
    intro q hq hne
    have hex := exists_reachIn hq
    have hd : depth q = Nat.find hex := dif_pos hex
    have hspec := Nat.find_spec hex
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := by
      rcases h : Nat.find hex with _ | n
      · rw [h] at hspec; exact absurd hspec hne
      · exact ⟨n, rfl⟩
    rw [hn] at hspec
    obtain ⟨q', hq', hadj⟩ := hspec
    refine ⟨q', hadj, reflTransGen_of_reachIn hq', ?_⟩
    have hex' : ∃ m, ReachIn Adj r m q' := ⟨n, hq'⟩
    have : depth q' ≤ n := by
      rw [show depth q' = Nat.find hex' from dif_pos hex']
      exact Nat.find_min' hex' hq'
    omega
  choose! par hpar using key
  exact ⟨depth, par, hpar⟩

end Parent

section Transversal

variable {G X ι : Type*} [Group G] [MulAction G X]

/-- Neighbours along an edge set `E`: an edge `(q, i)` joins `q` to `gen i • q`. -/
def EdgeAdj (gen : ι → G) (E : Set (X × ι)) (q q' : X) : Prop :=
  ∃ i, ((q, i) ∈ E ∧ gen i • q = q') ∨ ((q', i) ∈ E ∧ gen i • q' = q)

/-- A transversal read along parent edges: each point other than the root is reached from its
parent along an edge in `PE`, and `t` follows those edges. -/
lemma exists_transversal (gen : ι → G) (E : Set (X × ι)) (r : X) :
    ∃ (depth : X → ℕ) (par : X → X) (t : X → G) (PE : Set (X × ι)),
      t r = 1 ∧ PE ⊆ E ∧ (∀ e ∈ PE, t (gen e.2 • e.1) = gen e.2 * t e.1) ∧
      ∀ q, Relation.ReflTransGen (EdgeAdj gen E) r q → q ≠ r →
        Relation.ReflTransGen (EdgeAdj gen E) r (par q) ∧ depth (par q) < depth q ∧
        ∃ i, ((par q, i) ∈ PE ∧ gen i • par q = q ∧ t q = gen i * t (par q)) ∨
          ((q, i) ∈ PE ∧ gen i • q = par q ∧ t q = (gen i)⁻¹ * t (par q)) := by
  classical
  obtain ⟨depth, par, hpar⟩ := exists_depth_parent (EdgeAdj gen E) r
  set R := Relation.ReflTransGen (EdgeAdj gen E) r
  have hstep : ∀ q, R q → q ≠ r → ∃ s : G, ∃ i,
      ((par q, i) ∈ E ∧ gen i • par q = q ∧ s = gen i) ∨
        ((q, i) ∈ E ∧ gen i • q = par q ∧ s = (gen i)⁻¹) := by
    intro q h1 h2
    obtain ⟨i, hi | hi⟩ := (hpar q h1 h2).1
    · exact ⟨gen i, i, Or.inl ⟨hi.1, hi.2, rfl⟩⟩
    · exact ⟨(gen i)⁻¹, i, Or.inr ⟨hi.1, hi.2, rfl⟩⟩
  choose! step hstep using hstep
  let t : X → G := (measure depth).wf.fix fun q rec ↦
    if h : R q ∧ q ≠ r then step q * rec (par q) (hpar q h.1 h.2).2.2 else 1
  have ht : ∀ q, t q = if R q ∧ q ≠ r then step q * t (par q) else 1 := by
    intro q
    rw [show t q = _ from (measure depth).wf.fix_eq _ q]
    split_ifs <;> rfl
  let PE : Set (X × ι) := {e | ∃ q, R q ∧ q ≠ r ∧
    ((e = (par q, e.2) ∧ e ∈ E ∧ gen e.2 • par q = q ∧ step q = gen e.2) ∨
      (e = (q, e.2) ∧ e ∈ E ∧ gen e.2 • q = par q ∧ step q = (gen e.2)⁻¹))}
  refine ⟨depth, par, t, PE, by simp [ht], ?_, ?_, ?_⟩
  · rintro e ⟨q, -, -, h | h⟩
    · exact h.2.1
    · exact h.2.1
  · rintro ⟨q₀, i⟩ ⟨q, hq, hne, h | h⟩
    · obtain ⟨he, -, hg, hs⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hg, ht q, if_pos ⟨hq, hne⟩, hs]
    · obtain ⟨he, -, hg, hs⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hg, ht q₀, if_pos ⟨hq, hne⟩, hs, mul_inv_cancel_left]
  · intro q hq hne
    refine ⟨(hpar q hq hne).2.1, (hpar q hq hne).2.2, ?_⟩
    obtain ⟨i, hi | hi⟩ := hstep q hq hne
    · refine ⟨i, Or.inl ⟨⟨q, hq, hne, Or.inl ⟨rfl, hi.1, hi.2.1, hi.2.2⟩⟩, hi.2.1, ?_⟩⟩
      rw [ht q, if_pos ⟨hq, hne⟩, hi.2.2]
    · refine ⟨i, Or.inr ⟨⟨q, hq, hne, Or.inr ⟨rfl, hi.1, hi.2.1, hi.2.2⟩⟩, hi.2.1, ?_⟩⟩
      rw [ht q, if_pos ⟨hq, hne⟩, hi.2.2]

end Transversal


section Orbit

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of `q` under the powers of `a`. -/
def Orb (a : G) (q : X) : Set X := {q' | ∃ n : ℤ, a ^ n • q = q'}

lemma mem_orb_self (a : G) (q : X) : q ∈ Orb a q := ⟨0, by simp⟩

lemma zpow_smul_mem_orb (a : G) (q : X) (n : ℤ) : a ^ n • q ∈ Orb a q := ⟨n, rfl⟩

lemma pow_smul_mem_orb (a : G) (q : X) (n : ℕ) : a ^ n • q ∈ Orb a q := ⟨n, by simp⟩

lemma orb_eq_of_mem {a : G} {q q' : X} (h : q' ∈ Orb a q) : Orb a q' = Orb a q := by
  obtain ⟨n, rfl⟩ := h
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + n, by rw [zpow_add, mul_smul]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k - n, by rw [← mul_smul, ← zpow_add, sub_add_cancel]⟩

lemma mem_orb_trans {a : G} {q q' q'' : X} (h : q' ∈ Orb a q) (h' : q'' ∈ Orb a q') :
    q'' ∈ Orb a q := orb_eq_of_mem h ▸ h'

/-- A point of the orbit that depends only on the orbit. -/
noncomputable def base (a : G) (q : X) : X := @Classical.epsilon _ ⟨q⟩ (· ∈ Orb a q)

lemma base_mem (a : G) (q : X) : base a q ∈ Orb a q :=
  @Classical.epsilon_spec _ (· ∈ Orb a q) ⟨q, mem_orb_self a q⟩

lemma base_eq_of_mem {a : G} {q q' : X} (h : q' ∈ Orb a q) : base a q' = base a q := by
  simp only [base, orb_eq_of_mem h]

lemma exists_pow_lt_period {a : G} {q q' : X} (h : q' ∈ Orb a q) (hp : 0 < period a q) :
    ∃ j < period a q, a ^ j • q = q' := by
  obtain ⟨n, rfl⟩ := h
  have h0 : 0 ≤ n % (period a q : ℤ) := Int.emod_nonneg _ (by omega)
  refine ⟨(n % (period a q : ℤ)).toNat, ?_, ?_⟩
  · have := Int.emod_lt_of_pos n (show (0 : ℤ) < period a q by omega)
    omega
  · rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_mod_period_smul]

end Orbit


section CocycleFacts

variable {G Ω Q : Type*} [Group G] [MulAction G Ω] [Group Q]

lemma cocycle_conj (g : G) (ℓ : Ω → Q) {m : ℕ} (hm : g ^ m = 1) (n : ℕ) (x : Ω) :
    cocycle g ℓ m (g ^ n • x) = cocycle g ℓ n x * cocycle g ℓ m x * (cocycle g ℓ n x)⁻¹ := by
  have h1 := cocycle_add g ℓ m n x
  have h2 := cocycle_add g ℓ n m x
  rw [hm, one_smul] at h2
  rw [add_comm, h2] at h1
  rw [eq_mul_inv_iff_mul_eq]
  exact h1.symm

lemma cocycle_mul (g : G) (ℓ : Ω → Q) {p : ℕ} {x : Ω} (hx : g ^ p • x = x) :
    ∀ r : ℕ, cocycle g ℓ (p * r) x = cocycle g ℓ p x ^ r
  | 0 => by simp [cocycle]
  | r + 1 => by
    have hx' : g ^ (p * r) • x = x := by
      rw [pow_mul]
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ, mul_smul, hx, ih]
    rw [Nat.mul_succ, add_comm, cocycle_add, hx', cocycle_mul g ℓ hx r, pow_succ']

end CocycleFacts

/-- The data of the reduction: generators, the subgroup, a word and a transversal. -/
structure Setup {ι : Type*} (C : ι → Type*) [∀ i, Group (C i)] where
  c : ∀ i, C i
  K : Subgroup (CoprodI C)
  w : List (ι × Bool)
  t : CoprodI C ⧸ K → CoprodI C

namespace Setup

variable {ι : Type*} {C : ι → Type*} [∀ i, Group (C i)] (P : Setup C)

/-- The generator of the `i`-th factor, in the free product. -/
noncomputable def gen (i : ι) : CoprodI C := CoprodI.of (P.c i)

/-- The base point. -/
def x0 : CoprodI C ⧸ P.K := ((1 : CoprodI C) : CoprodI C ⧸ P.K)

/-- The point reached from the base point by reading a word. -/
noncomputable def pt (w' : List (ι × Bool)) : CoprodI C ⧸ P.K := (w'.map (genLetter P.c)).prod • P.x0

/-- The points along the path of `w`. -/
def Path : Set (CoprodI C ⧸ P.K) := {q | ∃ w' ∈ P.w.tails, P.pt w' = q}

/-- The factors that occur in `w`. -/
def Ig : Set ι := {i | ∃ b, (i, b) ∈ P.w}

/-- `q` lies in the orbit, under a finite factor occurring in `w`, of a path point. -/
def InRet (i : ι) (q : CoprodI C ⧸ P.K) : Prop :=
  i ∈ P.Ig ∧ 0 < orderOf (P.c i) ∧ ∃ p ∈ P.Path, q ∈ Orb (P.gen i) p

/-- The finite piece of the coset graph. -/
def S : Set (CoprodI C ⧸ P.K) := P.Path ∪ {q | ∃ i, P.InRet i q}

/-- The edges: an edge `(q, i)` goes from `q` to `gen i • q`. -/
def E : Set ((CoprodI C ⧸ P.K) × ι) :=
  {e | e.2 ∈ P.Ig ∧ ((orderOf (P.c e.2) = 0 ∧ e.1 ∈ P.S ∧ P.gen e.2 • e.1 ∈ P.S) ∨
    (P.InRet e.2 e.1 ∧ P.gen e.2 • e.1 ≠ base (P.gen e.2) e.1))}

/-- The retained orbits, each given by its factor and its base point. -/
def RetIdx : Set (ι × (CoprodI C ⧸ P.K)) :=
  {r | ∃ q, P.InRet r.1 q ∧ r.2 = base (P.gen r.1) q}

/-- The Schreier element of an edge. -/
noncomputable def k (e : (CoprodI C ⧸ P.K) × ι) : CoprodI C :=
  (P.t (P.gen e.2 • e.1))⁻¹ * P.gen e.2 * P.t e.1

/-- The length of a retained orbit. -/
noncomputable def per (r : ι × (CoprodI C ⧸ P.K)) : ℕ := period (P.gen r.1) r.2

/-- The element of a retained orbit. -/
noncomputable def z (r : ι × (CoprodI C ⧸ P.K)) : CoprodI C :=
  (P.t r.2)⁻¹ * P.gen r.1 ^ P.per r * P.t r.2

/-- The index set of the free factors of `J`. -/
abbrev κ := P.E ⊕ P.RetIdx

/-- The element of the free product that each factor of `J` maps to. -/
noncomputable def elem : P.κ → CoprodI C
  | Sum.inl e => P.k e
  | Sum.inr r => P.z r

/-- The free product `J`: one cyclic factor for each edge and each retained orbit. -/
abbrev J := CoprodI fun x : P.κ ↦ Subgroup.zpowers (P.elem x)

/-- The map from `J`. -/
noncomputable def θ : P.J →* CoprodI C := CoprodI.lift fun x ↦ (Subgroup.zpowers (P.elem x)).subtype

/-- The generator of a factor of `J`. -/
noncomputable def gen' (x : P.κ) : P.J := CoprodI.of ⟨P.elem x, Subgroup.mem_zpowers _⟩

lemma θ_gen' (x : P.κ) : P.θ (P.gen' x) = P.elem x := by
  simp [θ, gen', CoprodI.lift_of]

open Classical in
/-- The element of `J` on an edge. -/
noncomputable def uE (e : (CoprodI C ⧸ P.K) × ι) : P.J :=
  if h : e ∈ P.E then P.gen' (Sum.inl ⟨e, h⟩) else 1

/-- The product of the edge elements along the first `j` steps of a retained orbit. -/
noncomputable def Pr (r : ι × (CoprodI C ⧸ P.K)) : ℕ → P.J
  | 0 => 1
  | j + 1 => P.uE (P.gen r.1 ^ j • r.2, r.1) * Pr r j

open Classical in
/-- The element of `J` on an edge or on the closing edge of a retained orbit. -/
noncomputable def u (e : (CoprodI C ⧸ P.K) × ι) : P.J :=
  if e ∈ P.E then P.uE e else
    if h : P.InRet e.2 e.1 ∧ P.gen e.2 • e.1 = base (P.gen e.2) e.1 then
      P.gen' (Sum.inr ⟨(e.2, base (P.gen e.2) e.1), show _ ∈ P.RetIdx from ⟨e.1, h.1, rfl⟩⟩) *
        (P.Pr (e.2, base (P.gen e.2) e.1) (P.per (e.2, base (P.gen e.2) e.1) - 1))⁻¹
    else 1

/-- The lift of a word to `J`. -/
noncomputable def gt : List (ι × Bool) → P.J
  | [] => 1
  | (i, b) :: w' => (if b then P.u (P.pt w', i) else (P.u ((P.gen i)⁻¹ • P.pt w', i))⁻¹) * gt w'


lemma orderOf_gen (i : ι) : orderOf (P.gen i) = orderOf (P.c i) :=
  orderOf_injective _ (CoprodI.of_injective i) _

lemma InRet.of_mem {i : ι} {q q' : CoprodI C ⧸ P.K} (hq : P.InRet i q) (h : q' ∈ Orb (P.gen i) q) :
    P.InRet i q' := by
  obtain ⟨hi, ho, p, hp, hqp⟩ := hq
  exact ⟨hi, ho, p, hp, mem_orb_trans hqp h⟩

lemma per_pos {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) (q' : CoprodI C ⧸ P.K) :
    0 < P.per (i, q') :=
  period_pos_of_orderOf_pos (by rw [orderOf_gen]; exact hq.2.1) _

lemma mem_E_of_lt {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) {j : ℕ}
    (hj : j + 1 < P.per (i, base (P.gen i) q)) :
    (P.gen i ^ j • base (P.gen i) q, i) ∈ P.E := by
  have hmem : P.gen i ^ j • base (P.gen i) q ∈ Orb (P.gen i) q :=
    mem_orb_trans (base_mem _ q) (pow_smul_mem_orb _ _ j)
  refine ⟨hq.1, Or.inr ⟨InRet.of_mem P hq hmem, ?_⟩⟩
  rw [base_eq_of_mem hmem, ← mul_smul, ← pow_succ']
  exact pow_smul_ne_of_lt_period (Nat.succ_pos j) hj

lemma θ_uE {e : (CoprodI C ⧸ P.K) × ι} (h : e ∈ P.E) : P.θ (P.uE e) = P.k e := by
  rw [uE, dif_pos h, θ_gen']
  rfl

lemma θ_Pr {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) :
    ∀ j < P.per (i, base (P.gen i) q), P.θ (P.Pr (i, base (P.gen i) q) j) =
      (P.t (P.gen i ^ j • base (P.gen i) q))⁻¹ * P.gen i ^ j * P.t (base (P.gen i) q)
  | 0, _ => by simp [Pr]
  | j + 1, hj => by
    rw [Pr, map_mul, θ_uE _ (P.mem_E_of_lt hq hj), θ_Pr hq j (by omega), k]
    simp only [← mul_smul, ← pow_succ', pow_succ]
    group

/-- The edges that a step of the word may use. -/
def StepOK (i : ι) (q : CoprodI C ⧸ P.K) : Prop :=
  i ∈ P.Ig ∧ ((orderOf (P.c i) = 0 ∧ q ∈ P.S ∧ P.gen i • q ∈ P.S) ∨ P.InRet i q)

lemma θ_u {i : ι} {q : CoprodI C ⧸ P.K} (h : P.StepOK i q) : P.θ (P.u (q, i)) = P.k (q, i) := by
  by_cases hE : (q, i) ∈ P.E
  · simp only [u, if_pos hE, θ_uE _ hE]
  have hR : P.InRet i q := by
    rcases h.2 with h2 | h2
    · exact absurd ⟨h.1, Or.inl h2⟩ hE
    · exact h2
  have hb : P.gen i • q = base (P.gen i) q := by
    by_contra hne
    exact hE ⟨h.1, Or.inr ⟨hR, hne⟩⟩
  simp only [u, if_neg hE, dif_pos (And.intro hR hb)]
  have hpos := P.per_pos hR (base (P.gen i) q)
  have hq : q ∈ Orb (P.gen i) (base (P.gen i) q) := by
    rw [orb_eq_of_mem (base_mem _ q)]
    exact mem_orb_self _ q
  obtain ⟨j, hj, hjq⟩ := exists_pow_lt_period hq hpos
  have hj1 : P.per (i, base (P.gen i) q) = j + 1 := by
    have : P.gen i ^ (j + 1) • base (P.gen i) q = base (P.gen i) q := by
      rw [pow_succ', mul_smul, hjq, hb]
    have hd := (pow_smul_eq_iff_period_dvd.mp this)
    exact le_antisymm (Nat.le_of_dvd (Nat.succ_pos j) hd) hj
  rw [map_mul, map_inv, θ_Pr _ hR _ (Nat.sub_lt hpos Nat.one_pos)]
  simp only [θ_gen']
  simp only [elem, z, k, hb, hj1, Nat.add_sub_cancel, hjq]
  rw [pow_succ']
  group

lemma pt_cons (p : ι × Bool) (w' : List (ι × Bool)) : P.pt (p :: w') = genLetter P.c p • P.pt w' := by
  simp [pt, mul_smul]

lemma pt_mem_path {w' : List (ι × Bool)} (h : w' <:+ P.w) : P.pt w' ∈ P.Path :=
  ⟨w', (List.mem_tails _ _).mpr h, rfl⟩

lemma θ_gt : ∀ w' : List (ι × Bool), w' <:+ P.w →
    P.θ (P.gt w') = (P.t (P.pt w'))⁻¹ * (w'.map (genLetter P.c)).prod * P.t P.x0
  | [], _ => by simp [gt, pt]
  | (i, b) :: w', h => by
    have h' : w' <:+ P.w := (List.suffix_cons _ _).trans h
    have hi : i ∈ P.Ig := ⟨b, h.subset List.mem_cons_self⟩
    have hp := P.pt_mem_path h'
    have hp' := P.pt_mem_path h
    rw [P.pt_cons] at hp' ⊢
    rw [gt, map_mul, θ_gt w' h', List.map_cons, List.prod_cons]
    cases b with
    | true =>
      have hs : P.StepOK i (P.pt w') := by
        rcases Nat.eq_zero_or_pos (orderOf (P.c i)) with h0 | h0
        · exact ⟨hi, Or.inl ⟨h0, Or.inl hp, Or.inl hp'⟩⟩
        · exact ⟨hi, Or.inr ⟨hi, h0, _, hp, mem_orb_self _ _⟩⟩
      simp only [if_true, θ_u _ hs, k, genLetter, gen] at hp' ⊢
      group
    | false =>
      have hs : P.StepOK i ((P.gen i)⁻¹ • P.pt w') := by
        rcases Nat.eq_zero_or_pos (orderOf (P.c i)) with h0 | h0
        · refine ⟨hi, Or.inl ⟨h0, Or.inl hp', ?_⟩⟩
          rw [smul_inv_smul]
          exact Or.inl hp
        · exact ⟨hi, Or.inr ⟨hi, h0, _, hp, ⟨-1, by simp⟩⟩⟩
      rw [if_neg Bool.false_ne_true, map_inv, θ_u _ hs]
      simp only [k, smul_inv_smul, genLetter, gen, Bool.false_eq_true, if_false]
      group

lemma θ_gt_w (ht : P.t P.x0 = 1) (hg : (P.w.map (genLetter P.c)).prod ∈ P.K) :
    P.θ (P.gt P.w) = (P.w.map (genLetter P.c)).prod := by
  have hx : P.pt P.w = P.x0 := by
    rw [pt, x0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simpa using hg
  rw [P.θ_gt _ List.suffix_rfl, hx, ht]
  group

/-! ### The finite piece and the transversal -/

/-- What the reduction needs of the transversal. -/
structure Good : Prop where
  t0 : P.t P.x0 = 1
  tree : ∃ depth : CoprodI C ⧸ P.K → ℕ, ∀ q ∈ P.S, q ≠ P.x0 → ∃ p ∈ P.S, depth p < depth q ∧
    ∃ i, ((p, i) ∈ P.E ∧ P.gen i • p = q ∧ P.t q = P.gen i * P.t p) ∨
      ((q, i) ∈ P.E ∧ P.gen i • q = p ∧ P.t q = (P.gen i)⁻¹ * P.t p)

lemma x0_mem_S : P.x0 ∈ P.S := Or.inl ⟨[], (List.mem_tails _ _).mpr List.nil_suffix, by simp [pt]⟩

lemma InRet.mem_S {i : ι} {q : CoprodI C ⧸ P.K} (h : P.InRet i q) : q ∈ P.S := Or.inr ⟨i, h⟩

lemma mem_S_of_mem_E {e : (CoprodI C ⧸ P.K) × ι} (h : e ∈ P.E) :
    e.1 ∈ P.S ∧ P.gen e.2 • e.1 ∈ P.S := by
  rcases h.2 with h2 | h2
  · exact ⟨h2.2.1, h2.2.2⟩
  · exact ⟨InRet.mem_S P h2.1, InRet.mem_S P (InRet.of_mem P h2.1 ⟨1, by simp⟩)⟩

/-- Induction along the tree. -/
lemma Good.induction (hP : P.Good) {R : CoprodI C ⧸ P.K → Prop} (h0 : R P.x0)
    (hstep : ∀ q ∈ P.S, ∀ p ∈ P.S, ∀ i, R p →
      ((p, i) ∈ P.E ∧ P.gen i • p = q ∧ P.t q = P.gen i * P.t p) ∨
      ((q, i) ∈ P.E ∧ P.gen i • q = p ∧ P.t q = (P.gen i)⁻¹ * P.t p) → R q) :
    ∀ q ∈ P.S, R q := by
  obtain ⟨depth, hd⟩ := hP.tree
  intro q
  induction h : depth q using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    intro hq
    by_cases hq0 : q = P.x0
    · exact hq0 ▸ h0
    obtain ⟨p, hp, hlt, i, hi⟩ := hd q hq hq0
    exact hstep q hq p hp i (ih _ (h ▸ hlt) p rfl hp) hi

lemma Good.t_smul (hP : P.Good) : ∀ q ∈ P.S, P.t q • P.x0 = q := by
  refine hP.induction P (by rw [hP.t0, one_smul]) ?_
  rintro q - p - i hp (⟨-, hgp, ht⟩ | ⟨-, hgq, ht⟩)
  · rw [ht, mul_smul, hp, hgp]
  · rw [ht, mul_smul, hp, ← hgq, inv_smul_smul]

lemma mem_K_iff (g : CoprodI C) : g ∈ P.K ↔ g • P.x0 = P.x0 := by
  rw [x0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simp

lemma Good.k_mem (hP : P.Good) {q : CoprodI C ⧸ P.K} {i : ι} (hq : q ∈ P.S)
    (hq' : P.gen i • q ∈ P.S) : P.k (q, i) ∈ P.K := by
  rw [mem_K_iff, k, mul_smul, mul_smul, hP.t_smul P q hq, inv_smul_eq_iff, hP.t_smul P _ hq']

lemma Good.z_mem (hP : P.Good) {r : ι × (CoprodI C ⧸ P.K)} (hr : r ∈ P.RetIdx) : P.z r ∈ P.K := by
  obtain ⟨q, hq, hr2⟩ := hr
  have h2 : InRet P r.1 r.2 := hr2 ▸ InRet.of_mem P hq (base_mem _ q)
  rw [mem_K_iff, z, mul_smul, mul_smul, hP.t_smul P _ (InRet.mem_S P h2), per,
    pow_period_smul, inv_smul_eq_iff, hP.t_smul P _ (InRet.mem_S P h2)]

lemma Good.elem_mem (hP : P.Good) (x : P.κ) : P.elem x ∈ P.K := by
  rcases x with ⟨e, he⟩ | ⟨r, hr⟩
  · exact hP.k_mem P (P.mem_S_of_mem_E he).1 (P.mem_S_of_mem_E he).2
  · exact hP.z_mem P hr

lemma Good.θ_mem (hP : P.Good) (x : P.J) : P.θ x ∈ P.K := by
  have : P.θ.range ≤ P.K := by
    refine CoprodI.lift_range_le (G := fun x : P.κ ↦ Subgroup.zpowers (P.elem x)) _ fun x ↦ ?_
    rintro _ ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact zpow_mem (hP.elem_mem P x) n
  exact this ⟨x, rfl⟩

/-! ### Connectedness and finiteness of the piece -/

/-- Joined by a path of edges. -/
def Conn (q q' : CoprodI C ⧸ P.K) : Prop := Relation.ReflTransGen (EdgeAdj P.gen P.E) q q'

variable {P} in
lemma Conn.symm {q q' : CoprodI C ⧸ P.K} (h : P.Conn q q') : P.Conn q' q := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih =>
    obtain ⟨i, hi⟩ := hab
    exact Relation.ReflTransGen.head ⟨i, hi.symm⟩ ih

variable {P} in
lemma Conn.trans {q q' q'' : CoprodI C ⧸ P.K} (h : P.Conn q q') (h' : P.Conn q' q'') :
    P.Conn q q'' := Relation.ReflTransGen.trans h h'

lemma conn_of_mem_E {q : CoprodI C ⧸ P.K} {i : ι} (h : (q, i) ∈ P.E) :
    P.Conn q (P.gen i • q) := Relation.ReflTransGen.single ⟨i, Or.inl ⟨h, rfl⟩⟩

lemma conn_orbit {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) :
    ∀ j < P.per (i, base (P.gen i) q), P.Conn (base (P.gen i) q) (P.gen i ^ j • base (P.gen i) q)
  | 0, _ => by rw [pow_zero, one_smul]; exact Relation.ReflTransGen.refl
  | j + 1, hj => by
    have := P.conn_of_mem_E (P.mem_E_of_lt hq hj)
    rw [← mul_smul, ← pow_succ'] at this
    exact (conn_orbit hq j (by omega)).trans this

lemma conn_base {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) : P.Conn (base (P.gen i) q) q := by
  have hq0 : q ∈ Orb (P.gen i) (base (P.gen i) q) := by
    rw [orb_eq_of_mem (base_mem _ q)]
    exact mem_orb_self _ q
  obtain ⟨j, hj, hjq⟩ := exists_pow_lt_period hq0 (P.per_pos hq _)
  have := P.conn_orbit hq j hj
  rwa [hjq] at this

lemma conn_smul {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) : P.Conn q (P.gen i • q) := by
  have hm : P.gen i • q ∈ Orb (P.gen i) q := ⟨1, by simp⟩
  have h2 := P.conn_base (InRet.of_mem P hq hm)
  rw [base_eq_of_mem hm] at h2
  exact (P.conn_base hq).symm.trans h2

lemma conn_path : ∀ w' : List (ι × Bool), w' <:+ P.w → P.Conn P.x0 (P.pt w')
  | [], _ => by simp only [pt, List.map_nil, List.prod_nil, one_smul]; exact .refl
  | (i, b) :: w', h => by
    have h' : w' <:+ P.w := (List.suffix_cons _ _).trans h
    have hi : i ∈ P.Ig := ⟨b, h.subset List.mem_cons_self⟩
    have hp := P.pt_mem_path h'
    have hp' := P.pt_mem_path h
    refine (conn_path w' h').trans ?_
    rw [P.pt_cons] at hp' ⊢
    cases b with
    | true =>
      simp only [genLetter, if_true] at hp' ⊢
      rcases Nat.eq_zero_or_pos (orderOf (P.c i)) with h0 | h0
      · exact P.conn_of_mem_E ⟨hi, Or.inl ⟨h0, Or.inl hp, Or.inl hp'⟩⟩
      · exact P.conn_smul ⟨hi, h0, _, hp, mem_orb_self _ _⟩
    | false =>
      simp only [genLetter, Bool.false_eq_true, if_false] at hp' ⊢
      refine Conn.symm ?_
      have key : P.Conn ((P.gen i)⁻¹ • P.pt w') (P.gen i • (P.gen i)⁻¹ • P.pt w') := by
        rcases Nat.eq_zero_or_pos (orderOf (P.c i)) with h0 | h0
        · refine P.conn_of_mem_E ⟨hi, Or.inl ⟨h0, Or.inl hp', ?_⟩⟩
          rw [smul_inv_smul]
          exact Or.inl hp
        · exact P.conn_smul ⟨hi, h0, _, hp, ⟨-1, by simp⟩⟩
      rwa [smul_inv_smul] at key

lemma conn_of_mem_S {q : CoprodI C ⧸ P.K} (hq : q ∈ P.S) : P.Conn P.x0 q := by
  rcases hq with ⟨w', hw', rfl⟩ | ⟨i, hq⟩
  · exact P.conn_path w' ((List.mem_tails _ _).mp hw')
  obtain ⟨hi, h0, p, ⟨w', hw', rfl⟩, hqp⟩ := hq
  have hpR : P.InRet i (P.pt w') := ⟨hi, h0, _, ⟨w', hw', rfl⟩, mem_orb_self _ _⟩
  have h1 := (P.conn_path w' ((List.mem_tails _ _).mp hw')).trans (P.conn_base hpR).symm
  rw [← base_eq_of_mem hqp] at h1
  exact h1.trans (P.conn_base ⟨hi, h0, _, ⟨w', hw', rfl⟩, hqp⟩)

lemma mem_S_of_conn {q : CoprodI C ⧸ P.K} (h : P.Conn P.x0 q) : q ∈ P.S := by
  induction h with
  | refl => exact P.x0_mem_S
  | tail _ hab _ =>
    obtain ⟨i, ⟨he, rfl⟩ | ⟨he, -⟩⟩ := hab
    · exact (P.mem_S_of_mem_E he).2
    · exact (P.mem_S_of_mem_E he).1

lemma path_finite : P.Path.Finite :=
  (P.w.tails.map P.pt).finite_toSet.subset (by
    rintro _ ⟨w', hw', rfl⟩
    exact List.mem_map.mpr ⟨w', hw', rfl⟩)

lemma Ig_finite : P.Ig.Finite :=
  (P.w.map Prod.fst).finite_toSet.subset (by
    rintro i ⟨b, h⟩
    exact List.mem_map.mpr ⟨(i, b), h, rfl⟩)

lemma S_finite : P.S.Finite := by
  refine P.path_finite.union ((P.Ig_finite.biUnion fun i _ ↦ P.path_finite.biUnion fun p _ ↦
    (Set.finite_Iio (orderOf (P.c i))).image fun j ↦ P.gen i ^ j • p).subset ?_)
  rintro q ⟨i, hi, h0, p, hp, hqp⟩
  have hpos : 0 < period (P.gen i) p := period_pos_of_orderOf_pos (by rw [orderOf_gen]; exact h0) _
  obtain ⟨j, hj, rfl⟩ := exists_pow_lt_period hqp hpos
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iio]
  refine ⟨i, hi, p, hp, j, lt_of_lt_of_le hj ?_, rfl⟩
  rw [← orderOf_gen]
  exact period_le_orderOf (by rw [orderOf_gen]; exact h0) _

lemma E_finite : P.E.Finite :=
  (P.S_finite.prod P.Ig_finite).subset fun _ he ↦ ⟨(P.mem_S_of_mem_E he).1, he.1⟩

lemma RetIdx_finite : P.RetIdx.Finite :=
  (P.Ig_finite.prod P.S_finite).subset fun _ ⟨q, hq, hr⟩ ↦
    ⟨hq.1, hr ▸ InRet.mem_S P (InRet.of_mem P hq (base_mem _ q))⟩

/-! ### The action on `Ω × Q` -/

section Action

variable (L : Subgroup (CoprodI C)) {Q : Type*} [Group Q] (f : P.J →* Q)

/-- The coset of `L` that a point of the finite piece goes to. -/
def ω (q : CoprodI C ⧸ P.K) : CoprodI C ⧸ L := (P.t q : CoprodI C ⧸ L)

open Classical in
/-- The labels of the twisted action. -/
noncomputable def ℓ (i : ι) (x : CoprodI C ⧸ L) : Q :=
  if h : ∃ q ∈ P.S, P.ω L q = x then f (P.u (h.choose, i)) else 1

variable {P L f}

lemma ℓ_ω (hinj : Set.InjOn (P.ω L) P.S) {q : CoprodI C ⧸ P.K} (hq : q ∈ P.S) (i : ι) :
    P.ℓ L f i (P.ω L q) = f (P.u (q, i)) := by
  have h : ∃ q' ∈ P.S, P.ω L q' = P.ω L q := ⟨q, hq, rfl⟩
  rw [ℓ, dif_pos h, hinj h.choose_spec.1 hq h.choose_spec.2]

lemma gen_smul_ω (hP : P.Good) (hKL : P.K ≤ L) {q : CoprodI C ⧸ P.K} {i : ι} (hq : q ∈ P.S)
    (hq' : P.gen i • q ∈ P.S) : P.gen i • P.ω L q = P.ω L (P.gen i • q) := by
  rw [ω, ω, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
  convert inv_mem (hKL (hP.k_mem P hq hq')) using 1
  simp [k, mul_assoc]

lemma u_eq_one {i : ι} (hm : 0 < orderOf (P.c i)) {q : CoprodI C ⧸ P.K} (hq : ¬ P.InRet i q) :
    P.u (q, i) = 1 := by
  have hE : (q, i) ∉ P.E := by
    rintro ⟨-, h | h⟩
    · exact absurd h.1 hm.ne'
    · exact hq h.1
  simp only [u, if_neg hE]
  rw [dif_neg (fun h ↦ hq h.1)]

lemma orbit_ω (hP : P.Good) (hKL : P.K ≤ L) {i : ι} {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) :
    ∀ j : ℕ, P.ω L (P.gen i ^ j • base (P.gen i) q) = P.gen i ^ j • P.ω L (base (P.gen i) q)
  | 0 => by simp
  | j + 1 => by
    have hmem : P.gen i ^ j • base (P.gen i) q ∈ Orb (P.gen i) q :=
      mem_orb_trans (base_mem _ q) (pow_smul_mem_orb _ _ j)
    have h1 := InRet.mem_S P (InRet.of_mem P hq hmem)
    have h2 := InRet.mem_S P (InRet.of_mem P hq (mem_orb_trans hmem
      (⟨1, by simp⟩ : P.gen i • (P.gen i ^ j • base (P.gen i) q) ∈
        Orb (P.gen i) (P.gen i ^ j • base (P.gen i) q))))
    rw [pow_succ', mul_smul, mul_smul, ← orbit_ω hP hKL hq j, gen_smul_ω hP hKL h1 h2]

lemma cocycle_Pr (hP : P.Good) (hKL : P.K ≤ L) (hinj : Set.InjOn (P.ω L) P.S) {i : ι}
    {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) :
    ∀ j < P.per (i, base (P.gen i) q),
      cocycle (P.gen i) (P.ℓ L f i) j (P.ω L (base (P.gen i) q)) = f (P.Pr (i, base (P.gen i) q) j)
  | 0, _ => by simp [cocycle, Pr]
  | j + 1, hj => by
    have hmem : P.gen i ^ j • base (P.gen i) q ∈ Orb (P.gen i) q :=
      mem_orb_trans (base_mem _ q) (pow_smul_mem_orb _ _ j)
    have hS := InRet.mem_S P (InRet.of_mem P hq hmem)
    rw [cocycle, cocycle_Pr hP hKL hinj hq j (by omega), ← orbit_ω hP hKL hq, ℓ_ω hinj hS, Pr,
      map_mul, u, if_pos (P.mem_E_of_lt hq hj)]

lemma cocycle_per (hP : P.Good) (hKL : P.K ≤ L) (hinj : Set.InjOn (P.ω L) P.S) {i : ι}
    {q : CoprodI C ⧸ P.K} (hq : P.InRet i q) :
    cocycle (P.gen i) (P.ℓ L f i) (P.per (i, base (P.gen i) q)) (P.ω L (base (P.gen i) q)) =
      f (P.gen' (Sum.inr ⟨(i, base (P.gen i) q), q, hq, rfl⟩)) := by
  have hpos := P.per_pos hq (base (P.gen i) q)
  obtain ⟨n, hn⟩ : ∃ n, P.per (i, base (P.gen i) q) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  have hmem : P.gen i ^ n • base (P.gen i) q ∈ Orb (P.gen i) q :=
    mem_orb_trans (base_mem _ q) (pow_smul_mem_orb _ _ n)
  have hR := InRet.of_mem P hq hmem
  have hb : base (P.gen i) (P.gen i ^ n • base (P.gen i) q) = base (P.gen i) q := base_eq_of_mem hmem
  have hcl : P.gen i • P.gen i ^ n • base (P.gen i) q = base (P.gen i) q := by
    rw [← mul_smul, ← pow_succ', ← hn]
    exact pow_period_smul _ _
  have hE : (P.gen i ^ n • base (P.gen i) q, i) ∉ P.E := by
    rintro ⟨-, h | h⟩
    · exact absurd h.1 (ne_of_gt hq.2.1)
    · exact h.2 (by rw [hcl, hb])
  rw [hn, cocycle, cocycle_Pr hP hKL hinj hq n (by omega), ← orbit_ω hP hKL hq,
    ℓ_ω hinj (InRet.mem_S P hR), u, if_neg hE, dif_pos ⟨hR, by rw [hcl, hb]⟩, map_mul, map_inv]
  simp only [hb, hn, Nat.add_sub_cancel, inv_mul_cancel_right]

lemma twist_pow_orderOf (hP : P.Good) (hKL : P.K ≤ L) (hinj : Set.InjOn (P.ω L) P.S) (i : ι) :
    twist (P.gen i) (P.ℓ L f i) ^ orderOf (P.c i) = 1 := by
  rcases Nat.eq_zero_or_pos (orderOf (P.c i)) with hm | hm
  · rw [hm, pow_zero]
  have hg : P.gen i ^ orderOf (P.c i) = 1 := by rw [← orderOf_gen]; exact pow_orderOf_eq_one _
  have key : ∀ x, cocycle (P.gen i) (P.ℓ L f i) (orderOf (P.c i)) x = 1 := by
    intro x
    by_cases hex : ∃ n : ℕ, ∃ q, P.InRet i q ∧ P.gen i ^ n • x = P.ω L q
    · obtain ⟨n, q, hq, hx⟩ := hex
      rw [← conj_eq_one_iff (a := cocycle (P.gen i) (P.ℓ L f i) n x),
        ← cocycle_conj _ _ hg, hx]
      have hq0 : q ∈ Orb (P.gen i) (base (P.gen i) q) := by
        rw [orb_eq_of_mem (base_mem _ q)]
        exact mem_orb_self _ q
      obtain ⟨j, -, hj⟩ := exists_pow_lt_period hq0 (P.per_pos hq _)
      rw [← hj, orbit_ω hP hKL hq, cocycle_conj _ _ hg, conj_eq_one_iff]
      obtain ⟨r, hr⟩ : P.per (i, base (P.gen i) q) ∣ orderOf (P.c i) := by
        rw [← orderOf_gen]; exact period_dvd_orderOf _ _
      have hfix : P.gen i ^ P.per (i, base (P.gen i) q) • P.ω L (base (P.gen i) q) =
          P.ω L (base (P.gen i) q) := by
        rw [← orbit_ω hP hKL hq]
        exact congrArg _ (pow_period_smul _ _)
      rw [hr, cocycle_mul _ _ hfix, cocycle_per hP hKL hinj hq, ← map_pow, gen', ← map_pow]
      have : (⟨P.elem (Sum.inr ⟨(i, base (P.gen i) q), q, hq, rfl⟩), Subgroup.mem_zpowers _⟩ :
          Subgroup.zpowers (P.elem (Sum.inr ⟨(i, base (P.gen i) q), q, hq, rfl⟩))) ^ r = 1 := by
        have hc : ∀ a b : CoprodI C, (a⁻¹ * b * a) ^ r = a⁻¹ * b ^ r * a := fun a b ↦ by
          simpa using conj_pow (a := a⁻¹) (b := b) (i := r)
        have hz : P.z (i, base (P.gen i) q) ^ r = 1 := by
          rw [z, hc, ← pow_mul, ← hr, hg]
          group
        apply Subtype.ext
        rw [SubgroupClass.coe_pow]
        exact hz
      rw [this, map_one, map_one]
    · push Not at hex
      suffices ∀ n, cocycle (P.gen i) (P.ℓ L f i) n x = 1 from this _
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [cocycle, ih, mul_one, ℓ]
        split_ifs with h
        · have hR : ¬ P.InRet i h.choose := fun hR ↦ hex n _ hR h.choose_spec.2.symm
          rw [u_eq_one hm hR, map_one]
        · rfl
  refine Equiv.ext fun ⟨x, a⟩ ↦ ?_
  rw [twist_pow_apply, hg, one_smul, key, one_mul]
  rfl

lemma gen'_eq_one {x : P.κ} (h : P.elem x = 1) : P.gen' x = 1 := by
  rw [gen', show (⟨P.elem x, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (P.elem x)) = 1 from
    Subtype.ext h, map_one]

lemma zpowers_hom_ext {G H : Type*} [Group G] [Group H] {a : G}
    {φ ψ : Subgroup.zpowers a →* H} (h : φ ⟨a, Subgroup.mem_zpowers a⟩ = ψ ⟨a, Subgroup.mem_zpowers a⟩) :
    φ = ψ := by
  ext ⟨y, hy⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have : (⟨a ^ n, hy⟩ : Subgroup.zpowers a) = ⟨a, Subgroup.mem_zpowers a⟩ ^ n :=
    Subtype.ext (by simp)
  rw [this, map_zpow, map_zpow, h]

theorem exists_lambda (hc : ∀ i (x : C i), x ∈ Subgroup.zpowers (P.c i)) (hP : P.Good)
    (hKL : P.K ≤ L) (hinj : Set.InjOn (P.ω L) P.S) :
    ∃ lam : L →* Q, ∀ x : P.J, lam ⟨P.θ x, hKL (hP.θ_mem P x)⟩ = f x := by
  obtain ⟨Φ, hgen, hΦ⟩ := exists_twistedAction P.c hc (P.ℓ L f) (twist_pow_orderOf hP hKL hinj)
  have hgen' : ∀ i, Φ (P.gen i) = twist (P.gen i) (P.ℓ L f i) :=
    fun i ↦ Equiv.ext fun ⟨x, a⟩ ↦ hgen i x a
  set ω0 : CoprodI C ⧸ L := ((1 : CoprodI C) : CoprodI C ⧸ L) with hω0
  have hL : ∀ h ∈ L, h • ω0 = ω0 := fun h hh ↦ by
    rw [hω0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
    simpa using hh
  let lam : L →* Q := MonoidHom.mk' (fun h ↦ (Φ h (ω0, 1)).2) fun a b ↦ by
    simp only [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply]
    rw [hΦ (b : CoprodI C) ω0 1, hL _ b.2, hΦ (a : CoprodI C) ω0, mul_one]
  have hω : P.ω L P.x0 = ω0 := by simp [ω, hP.t0, hω0]
  have hTP : ∀ q ∈ P.S, Φ (P.t q) (ω0, 1) = (P.ω L q, 1) := by
    refine hP.induction P (by rw [hP.t0, map_one, hω]; rfl) ?_
    rintro q - p - i hp (⟨he, hgp, ht⟩ | ⟨he, hgq, ht⟩)
    · have hk : P.elem (Sum.inl ⟨(p, i), he⟩) = 1 := by
        simp [elem, k, hgp, ht]
      rw [ht, map_mul, Equiv.Perm.mul_apply, hp, hgen', twist_apply,
        ℓ_ω hinj (P.mem_S_of_mem_E he).1, u, if_pos he, uE, dif_pos he, gen'_eq_one hk,
        map_one, mul_one, ω, ω, ht, MulAction.Quotient.smul_mk, smul_eq_mul]
    · have hk : P.elem (Sum.inl ⟨(q, i), he⟩) = 1 := by
        simp [elem, k, hgq, ht]
      have h1 : Φ (P.gen i) (P.ω L q, 1) = (P.ω L p, 1) := by
        rw [hgen', twist_apply, ℓ_ω hinj (P.mem_S_of_mem_E he).1, u, if_pos he, uE, dif_pos he,
          gen'_eq_one hk, map_one, mul_one, ω, ω, ht, MulAction.Quotient.smul_mk, smul_eq_mul,
          mul_inv_cancel_left]
      rw [ht, map_mul, map_inv, Equiv.Perm.mul_apply, hp, Equiv.Perm.inv_eq_iff_eq, h1]
  have hback : ∀ q ∈ P.S, ∀ b, (Φ (P.t q))⁻¹ (P.ω L q, b) = (ω0, b) := by
    intro q hq b
    rw [Equiv.Perm.inv_eq_iff_eq, hΦ, hTP q hq, one_mul, hω0, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_one]
    rfl
  refine ⟨lam, fun x ↦ ?_⟩
  have : (lam.comp (P.θ.codRestrict L fun x ↦ hKL (hP.θ_mem P x))) = f := by
    refine CoprodI.ext_hom _ _ fun y ↦ zpowers_hom_ext ?_
    change (Φ (P.θ (P.gen' y)) (ω0, 1)).2 = f (P.gen' y)
    rw [θ_gen']
    rcases y with ⟨⟨q, i⟩, he⟩ | ⟨⟨i, b⟩, hr⟩
    · have hS := P.mem_S_of_mem_E he
      simp only [elem, k, map_mul, map_inv, Equiv.Perm.mul_apply]
      rw [hTP q hS.1, hgen', twist_apply, gen_smul_ω hP hKL hS.1 hS.2, mul_one,
        hback _ hS.2, ℓ_ω hinj hS.1, u, if_pos he, uE, dif_pos he]
    · obtain ⟨q, hq, hb⟩ := hr
      simp only at hb
      subst hb
      have hS := InRet.mem_S P (InRet.of_mem P hq (base_mem _ q))
      have hfix : P.gen i ^ P.per (i, base (P.gen i) q) • P.ω L (base (P.gen i) q) =
          P.ω L (base (P.gen i) q) := by
        rw [← orbit_ω hP hKL hq]
        exact congrArg _ (pow_period_smul _ _)
      simp only [elem, z, map_mul, map_inv, map_pow, Equiv.Perm.mul_apply]
      rw [hTP _ hS, hgen', twist_pow_apply, hfix, cocycle_per hP hKL hinj hq, mul_one, hback _ hS]
  exact DFunLike.congr_fun this x

end Action

end Setup

/-- The reduction to a finite free product of cyclic groups: an element `g` of a subgroup `K`
of a free product of cyclic groups is the image of an element of a finite free product `J` of
cyclic groups, mapping into `K`, such that every homomorphism from `J` extends through every
subgroup `L ≥ K` that avoids a finite set `T` disjoint from `K`. -/
theorem exists_reduction {ι : Type u} {C : ι → Type v} [∀ i, Group (C i)] (c : ∀ i, C i)
    (hc : ∀ i (x : C i), x ∈ Subgroup.zpowers (c i)) (K : Subgroup (CoprodI C)) (g : CoprodI C)
    (hg : g ∈ K) :
    ∃ (κ : Type (max u v)) (D : κ → Type (max u v)) (_ : Finite κ) (_ : ∀ k, Group (D k))
      (_ : ∀ k, IsCyclic (D k)) (θ : CoprodI D →* CoprodI C) (g' : CoprodI D)
      (T : Set (CoprodI C)), T.Finite ∧ θ g' = g ∧ (∀ x, θ x ∈ K) ∧ (∀ x ∈ T, x ∉ K) ∧
      ∀ L : Subgroup (CoprodI C), K ≤ L → (∀ x ∈ T, x ∉ L) →
        ∀ (Q : Type (max u v)) [Group Q] (f : CoprodI D →* Q),
          ∃ lam : L →* Q, ∀ x (hx : θ x ∈ L), lam ⟨θ x, hx⟩ = f x := by
  obtain ⟨w, hw⟩ := exists_word c hc g
  let P0 : Setup C := ⟨c, K, w, fun _ ↦ 1⟩
  obtain ⟨depth, par, t, PE, ht0, hPE, -, htree⟩ := exists_transversal P0.gen P0.E P0.x0
  let P : Setup C := ⟨c, K, w, t⟩
  have hP : P.Good := by
    refine ⟨ht0, depth, fun q hq hne ↦ ?_⟩
    obtain ⟨hpar, hd, i, hi⟩ := htree q (P.conn_of_mem_S hq) hne
    refine ⟨par q, P.mem_S_of_conn hpar, hd, i, ?_⟩
    rcases hi with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hPE h1, h2, h3⟩
    · exact Or.inr ⟨hPE h1, h2, h3⟩
  have hfin : Finite P.κ := by
    have := P.E_finite.to_subtype
    have := P.RetIdx_finite.to_subtype
    infer_instance
  let T : Set (CoprodI C) := (fun p : (CoprodI C ⧸ K) × (CoprodI C ⧸ K) ↦ (P.t p.1)⁻¹ * P.t p.2) ''
    {p | p.1 ∈ P.S ∧ p.2 ∈ P.S ∧ p.1 ≠ p.2}
  have hTfin : T.Finite := by
    refine Set.Finite.image _ ((P.S_finite.prod P.S_finite).subset ?_)
    rintro p ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  refine ⟨P.κ, fun x ↦ Subgroup.zpowers (P.elem x), hfin, inferInstance, inferInstance, P.θ,
    P.gt P.w, T, hTfin, ?_,
    hP.θ_mem P, ?_, ?_⟩
  · rw [hw]
    exact P.θ_gt_w ht0 (hw ▸ hg)
  · rintro _ ⟨⟨q, q'⟩, ⟨hq, hq', hne⟩, rfl⟩ hK
    rw [P.mem_K_iff, mul_smul, hP.t_smul P q' hq', inv_smul_eq_iff, hP.t_smul P q hq] at hK
    exact hne hK.symm
  · intro L hKL hT Q _ f
    have hinj : Set.InjOn (P.ω L) P.S := by
      intro q hq q' hq' heq
      by_contra hne
      exact hT _ ⟨⟨q, q'⟩, ⟨hq, hq', hne⟩, rfl⟩ (QuotientGroup.eq.mp heq)
    obtain ⟨lam, hlam⟩ := Setup.exists_lambda (P := P) (L := L) (f := f) hc hP hKL hinj
    exact ⟨lam, fun x _ ↦ hlam x⟩

end MeiriCommutators.Piece

end

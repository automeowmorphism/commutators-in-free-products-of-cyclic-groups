module

public import Mathlib

/-!
# Cyclic reduction in a free product of two groups
-/

public section

namespace MeiriCommutators

open Monoid

section Letters

variable (C : Bool → Type*) [∀ i, Group (C i)]

/-- A letter of `C false ∗ C true`, as an element of the free product. -/
@[expose] def letter : C false ⊕ C true → CoprodI C :=
  Sum.elim (fun x ↦ CoprodI.of x) fun y ↦ CoprodI.of y

@[simp] lemma letter_inl (x : C false) : letter C (.inl x) = CoprodI.of x := rfl

@[simp] lemma letter_inr (y : C true) : letter C (.inr y) = CoprodI.of y := rfl

/-- Every element of the free product is a product of letters. -/
lemma exists_list_prod_eq (w : CoprodI C) :
    ∃ l : List (C false ⊕ C true), (l.map (letter C)).prod = w := by
  induction w using CoprodI.induction_on with
  | one => exact ⟨[], rfl⟩
  | of i x => cases i; exacts [⟨[.inl x], by simp⟩, ⟨[.inr x], by simp⟩]
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by simp⟩

/-- Two letters from the same factor multiply to a letter. -/
lemma exists_letter_eq_mul {a b : C false ⊕ C true} (h : a.isLeft = b.isLeft) :
    ∃ c, letter C c = letter C a * letter C b := by
  rcases a with x | x <;> rcases b with y | y <;> simp at h
  exacts [⟨.inl (x * y), by simp⟩, ⟨.inr (x * y), by simp⟩]

/-- An alternating list of non-trivial letters that starts in `C false` and ends in `C true`
multiplies out to a product of pairs. -/
lemma exists_pairs : ∀ (x : C false) (l : List (C false ⊕ C true)),
    (Sum.inl x :: l).IsChain (fun a b ↦ a.isLeft ≠ b.isLeft) →
    (∀ a ∈ Sum.inl x :: l, letter C a ≠ 1) →
    (Sum.inl x :: l).getLast?.map Sum.isLeft = some false →
    ∃ p : List (C false × C true), p ≠ [] ∧ (∀ q ∈ p, q.1 ≠ 1 ∧ q.2 ≠ 1) ∧
      ((Sum.inl x :: l).map (letter C)).prod =
        (p.map fun q ↦ CoprodI.of q.1 * CoprodI.of q.2).prod
  | _, [], _, _, h => by simp at h
  | _, .inl _ :: _, h, _, _ => by simp at h
  | _, .inr _ :: .inr _ :: _, h, _, _ => by simp at h
  | x, [.inr y], _, h1, _ => by
    refine ⟨[(x, y)], by simp, ?_, by simp⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨fun h ↦ h1 (.inl x) (by simp) (by simp [h]),
      fun h ↦ h1 (.inr y) (by simp) (by simp [h])⟩
  | x, .inr y :: .inl x' :: l, h, h1, hl => by
    obtain ⟨p, -, hp1, hp⟩ := exists_pairs x' l (h.tail.tail)
      (fun a ha ↦ h1 a (by simp_all)) (by simpa using hl)
    refine ⟨(x, y) :: p, by simp, ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨fun h ↦ h1 (.inl x) (by simp) (by simp [h]),
        fun h ↦ h1 (.inr y) (by simp) (by simp [h])⟩, hp1⟩
    · simp only [List.map_cons, List.prod_cons, letter_inl, letter_inr] at hp ⊢
      rw [hp, mul_assoc]

end Letters

open Monoid in
/-- Every element of `C false ∗ C true` is conjugate to an element of a factor or to an
alternating product `x₁ y₁ ⋯ x_k y_k` of non-trivial elements, with `k ≥ 1`. -/
theorem exists_isConj_alternating (C : Bool → Type*) [∀ i, Group (C i)] (w : CoprodI C) :
    (∃ x : C false, IsConj w (CoprodI.of x)) ∨ (∃ y : C true, IsConj w (CoprodI.of y)) ∨
    ∃ l : List (C false × C true), l ≠ [] ∧ (∀ p ∈ l, p.1 ≠ 1 ∧ p.2 ≠ 1) ∧
      IsConj w (l.map fun p ↦ CoprodI.of p.1 * CoprodI.of p.2).prod := by
  obtain ⟨l, hl⟩ := exists_list_prod_eq C w
  have hw : IsConj w (l.map (letter C)).prod := hl ▸ IsConj.refl _
  clear hl
  induction hn : l.length using Nat.strong_induction_on generalizing l w with
  | _ n ih =>
  have step : ∀ l' : List (C false ⊕ C true), l'.length < l.length →
      IsConj (l.map (letter C)).prod (l'.map (letter C)).prod → _ :=
    fun l' hl' h ↦ ih _ (hn ▸ hl') w l' (hw.trans h) rfl
  clear ih hn
  rcases l with _ | ⟨a, l⟩
  · exact .inl ⟨1, by simpa using hw⟩
  rcases l.eq_nil_or_concat with rfl | ⟨m, c, rfl⟩
  · rcases a with x | y
    · exact .inl ⟨x, by simpa using hw⟩
    · exact .inr (.inl ⟨y, by simpa using hw⟩)
  rw [List.concat_eq_append] at hw step
  -- Delete a trivial letter.
  by_cases h1 : ∃ z ∈ a :: (m ++ [c]), letter C z = 1
  · obtain ⟨z, hz, hz1⟩ := h1
    obtain ⟨s, t, hst⟩ := List.append_of_mem hz
    refine step (s ++ t) (by rw [hst]; simp) ?_
    rw [hst]
    exact isConj_iff.2 ⟨1, by simp [hz1]⟩
  push Not at h1
  -- Merge two adjacent letters from the same factor.
  by_cases h2 : (a :: (m ++ [c])).IsChain (fun a b ↦ a.isLeft ≠ b.isLeft)
  swap
  · rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h2
    push Not at h2
    obtain ⟨d, e, s, t, hst, hde⟩ := h2
    obtain ⟨f, hf⟩ := exists_letter_eq_mul C hde
    refine step (s ++ f :: t) (by rw [hst]; simp) ?_
    rw [hst]
    exact isConj_iff.2 ⟨1, by simp [hf, mul_assoc]⟩
  -- Move the first letter to the end, where it merges with the last.
  by_cases h3 : a.isLeft = c.isLeft
  · obtain ⟨e, he⟩ := exists_letter_eq_mul C h3.symm
    refine step (m ++ [e]) (by simp) (isConj_iff.2 ⟨(letter C a)⁻¹, ?_⟩)
    simp [he, mul_assoc]
  right; right
  rcases a with x | y
  · obtain ⟨p, hp, hp1, hpe⟩ := exists_pairs C x (m ++ [c]) h2 h1 (by
      rw [← List.cons_append, List.getLast?_append]
      cases c <;> simp_all)
    exact ⟨p, hp, hp1, hpe ▸ hw⟩
  -- Starting in `C true`: move the first letter to the end.
  obtain ⟨x, l, hl⟩ : ∃ x l, m ++ [c] = Sum.inl x :: l := by
    rcases m with _ | ⟨b, m⟩
    · rcases c with x | y'
      · exact ⟨x, [], rfl⟩
      · simp at h3
    · rcases b with x | y'
      · exact ⟨x, m ++ [c], rfl⟩
      · simp at h2
  have hc : ((Sum.inl x :: l).getLast?.map Sum.isLeft) = some true := by
    rw [← hl, List.getLast?_append]
    cases c <;> simp_all
  rw [hl] at h1 h2 hw
  obtain ⟨p, hp, hp1, hpe⟩ := exists_pairs C x (l ++ [.inr y])
    (by
      rw [← List.cons_append, List.isChain_append]
      refine ⟨h2.tail, List.isChain_singleton _, ?_⟩
      revert hc
      cases (Sum.inl x :: l).getLast? <;> simp)
    (fun a ha ↦ h1 a (by simp at ha ⊢; tauto))
    (by rw [← List.cons_append, List.getLast?_append]; simp)
  refine ⟨p, hp, hp1, hw.trans (isConj_iff.2 ⟨(letter C (.inr y))⁻¹, ?_⟩)⟩
  rw [← hpe]
  simp [mul_assoc]

end MeiriCommutators

end

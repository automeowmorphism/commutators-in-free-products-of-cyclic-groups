# Commutators in free products of cyclic groups

[Hexagon publication](https://hexagonmath.org/2701.00956) · [Paper](paper.pdf) · [Lean statement](Challenge.lean) · [Lean proof](MeiriCommutators)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** (C. Meiri, [problem list of the 2023 workshop "Profinite Rigidity"](https://www.icmat.es/RT/2023/GGTLDGT/week_3_problem_list.pdf), Problem 36): "Let G be a free product of cyclic groups. Let g be an element which is a 1-commutator (i.e., of the form xyx⁻¹y⁻¹) in any finite quotient of G. Is g a 1-commutator in G?"

**Answer:** Yes, for any number of factors, each finite or infinite.

## Details

- **Known before:** the theorem for free groups, by [Khelif](https://doi.org/10.1016/j.jalgebra.2004.06.035), and for PSL₂(ℤ), a free product of cyclic groups of orders 2 and 3, by [Ghosh, Meiri and Sarnak](https://arxiv.org/abs/2110.11030). According to Meiri's comment in the problem list, their work covers all free products of cyclic groups of orders 2, 3 or infinity. We found no earlier answer to the general question, but could not search everywhere.
- **Idea of the proof:** reduce to two cyclic factors, and then compute the trace of the element in a family of representations by 2 × 2 matrices over a finite field.
- **Not covered:** the same question for other words in free groups, which Meiri also mentions.
- **In Lean:** the full theorem, with nothing assumed beyond Lean's standard axioms and only [mathlib](https://github.com/leanprover-community/mathlib4) as a dependency.
- **Written by:** GPT-6.3 Astra found the proof and wrote the Lean statement. Claude Opus 5.5 wrote the Lean proof, and Claude Opus 5.6 the paper. Not peer reviewed.

## Checking the Lean proof

[`Challenge.lean`](Challenge.lean) holds only the definition and the statement, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).

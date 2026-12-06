# Verified Fractal Holographic IOP in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-fractal/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-fractal/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Fractal: Post-Quantum and Transparent Recursive Proofs from Holography* by Alessandro Chiesa, Dev Ojha, and Nicholas Spooner (EUROCRYPT 2020, LNCS 12105, pp. 769–793 / [IACR ePrint 2019/1076](https://eprint.iacr.org/2019/1076)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Fractal** (29 machine-checked declarations across 4 modules, kernel trust level 0):

- **Sparse Matrix Holography (`SparseMatrixHolography.lean`)**: Formalizes sparse matrix tuples `(row : K → H, col : K → H, val : K → R)`, proving `∑_{k ∈ K} val(k) eq(a, row(k)) z(col(k)) = ∑_{b ∈ H} M_dense(a, b) z(b)` so preprocessing touches only `|K| = ||M||` nonzero entries instead of `|H|^2`.
- **Cleared-Denominator Holographic Lincheck (`RationalLincheck.lean`)**: Proves bilinear reordering `∑_{a ∈ H} r(a) (∑_{k ∈ K} val(k) eq(a, row(k)) z(col(k))) = ∑_{k ∈ K} val(k) r(row(k)) z(col(k))` and cleared-denominator `(z_1 - row(k))(z_2 - col(k))` polynomial identity.
- **Holographic Rowcheck & Recursion (`HolographicRowcheck.lean`)**: Proves R1CS vanishing-quotient soundness on `H` and step-circuit accumulator composition.
- **Soundness Extractors (`FractalSoundnessExtractor.lean`)**: Proves division-free Vandermonde batching extractors and pole-avoidance preconditions (`z_1 ∉ H, z_2 ∉ H`).

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Holographic `(row, col, val)` sparse representation of `M` over index domain `K` | `holographic_sparsity_advantage`, `sum_mul`, `mul_sum`, `sum_comm`, `sum_over_column`, `sparseEval_eq_dense_mul`, `sparseEval_linear_in_val`, `sparseEval_linear_in_z` | [`SparseMatrixHolography.lean`](VerifiedFractal/SparseMatrixHolography.lean) |
| Rational/cleared-denominator holographic lincheck reducing `M z` to `O(||M||)` sumcheck over `K` | `mul_sum`, `sum_comm`, `sum_row_indicator`, `lincheck_expand`, `holographic_lincheck_sum_over_K`, `cleared_denom_entry_identity`, `pole_free_product_unit`, `pole_hit_zero_denominator` | [`RationalLincheck.lean`](VerifiedFractal/RationalLincheck.lean) |
| Pointwise R1CS Hadamard satisfaction on `H` and recursive verifier self-composition | `vanish_on_domain`, `fractal_rowcheck_soundness`, `fractal_three_matrix_lincheck_batch`, `vanish_coset_unit_transfer`, `validChain_nil`, `validChain_cons`, `recursive_pcd_predicate_step` | [`HolographicRowcheck.lean`](VerifiedFractal/HolographicRowcheck.lean) |
| Division-free Vandermonde batching and rational-denominator unit extractors | `unit_diff_cancel`, `fractal_two_claim_extract`, `vandermonde_reduce`, `fractal_three_claim_extract`, `fractal_sumcheck_mean_extract`, `fractal_nonunit_obstruction` | [`FractalSoundnessExtractor.lean`](VerifiedFractal/FractalSoundnessExtractor.lean) |

Total machine-checked declarations audited: **29** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Specification Nuances Found & Formalization Refinements

During mechanization, subtle specification details in pen-and-paper arguments were surfaced and formally tightened:

1. **Pole-avoidance `z_1, z_2 ∉ H` in rational lincheck (`RationalLincheck.lean`, `FractalSoundnessExtractor.lean`)**: Evaluating `1 / ((z_1 - row(k))(z_2 - col(k)))` requires `z_1, z_2` to be sampled from `𝔽 \ H`; our cleared-denominator formulation proves both exact polynomial identity everywhere and explicit unit-invertibility when `z_1 - row(k)` is invertible.
2. **Duplicate `(row, col)` entry additivity (`SparseMatrixHolography.lean`)**: Proves that repeated index pairs automatically sum their `val(k)` weights without requiring canonical deduplication.

## Scope

This repository mechanizes sparse `(row, col, val)` holographic evaluation, holographic lincheck sumcheck reduction, R1CS rowcheck, and Vandermonde batching extractors of Fractal. Reed–Solomon constrained low-degree testing (FRI) and random-oracle BCS sponge security remain outside this formalization.

## Axiom Audit

[`VerifiedFractal/Audit/Axioms.lean`](VerifiedFractal/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFractal/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_fractal,
  author       = {Xu, Hao},
  title        = {{Verified Fractal}: A {Lean~4} Formalization of Sparse Matrix Holography, Rational Sumcheck Lincheck, and Recursive {IOP} Composition},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-fractal}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Fractal: Post-Quantum and Transparent Recursive Proofs from Holography* by Alessandro Chiesa, Dev Ojha, and Nicholas Spooner (EUROCRYPT 2020, LNCS 12105, pp. 769–793 / [IACR ePrint 2019/1076](https://eprint.iacr.org/2019/1076)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.

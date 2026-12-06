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

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of Fractal's holographic preprocessing IOP, two verification obstacles in rational sparse encoding surfaced and were solved:

1. **Pole Collisions in Rational Sparse-Matrix Indexing `val(k) / ((α - row(k))(β - col(k)))` ([`RationalLincheck.lean`](VerifiedFractal/RationalLincheck.lean), [`SparseMatrixHolography.lean`](VerifiedFractal/SparseMatrixHolography.lean))**:
   - **Open Problem During Verification**: Fractal achieves `O(|K|)` holographic verification (independent of `N^2` dense matrix size) by encoding non-zero R1CS entries over an index domain `K` via `(row, col, val)` polynomials and checking a rational sumcheck with denominators `(α - row(k))(β - col(k))`. If `(α, β)` hits `H × H`, a denominator vanishes (`pole_hit_zero_denominator`), invalidating cleared-denominator polynomial soundness.
   - **Our Solution**: We formalize the pole-hit breakdown (`pole_hit_zero_denominator`), prove unit invertibility of the product denominator whenever `α, β ∉ H` (`pole_free_product_unit`), and establish the exact cleared-denominator holographic lincheck identity (`cleared_denom_entry_identity`) alongside `|K| < N^2` sparsity savings (`holographic_sparsity_advantage`).
2. **Multi-Matrix Batch Extraction Over General Commutative Rings ([`FractalSoundnessExtractor.lean`](VerifiedFractal/FractalSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Batching `(A, B, C)` holographic oracle openings fails when challenge differences hit zero divisors (`fractal_nonunit_obstruction`).
   - **Our Solution**: We prove division-free 3-claim Vandermonde extraction (`fractal_three_claim_extract`) over arbitrary `[CommRing R]`.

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

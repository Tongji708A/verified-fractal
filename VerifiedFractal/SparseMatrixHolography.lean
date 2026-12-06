import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Sparse holographic matrix evaluation from Fractal
(Chiesa, Ojha, Spooner, EUROCRYPT 2020).

A matrix is stored as triples `(row k, col k, val k)`. Evaluating it on a
holographic vector `z` touches one entry per triple, and agrees with the
dense matrix-vector product.
-/

open Finset BigOperators

namespace VerifiedFractal.SparseMatrixHolography

/-- Holographic index length in the Fractal R1CS encoding. -/
def H_size : Nat := 65536

/-- Number of nonzero triples in a 3-sparse R1CS of that length. -/
def K_size : Nat := 3 * 65536

/-- Three nonzeros per row is far below a dense `H × H` matrix. -/
theorem holographic_sparsity_advantage : K_size < H_size * H_size := by
  decide

variable {K H R : Type} [CommRing R]

lemma sum_mul (s : Finset K) (f : K → R) (c : R) :
    (∑ k ∈ s, f k) * c = ∑ k ∈ s, f k * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => simp only [Finset.sum_cons hk, add_mul, ih]

lemma mul_sum (c : R) (s : Finset K) (f : K → R) :
    c * ∑ k ∈ s, f k = ∑ k ∈ s, c * f k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => simp only [Finset.sum_cons hk, mul_add, ih]

lemma sum_comm (s : Finset K) (t : Finset H) (f : K → H → R) :
    (∑ k ∈ s, ∑ b ∈ t, f k b) = ∑ b ∈ t, ∑ k ∈ s, f k b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    simp only [Finset.sum_cons hk, ih, ← Finset.sum_add_distrib]

variable [DecidableEq H]

/-- One triple contributes `val k * z (col k)` only on its own row. -/
lemma sum_over_column [Fintype H] (row col : K → H) (val : K → R) (z : H → R) (a : H) (k : K) :
    (∑ b : H, (if row k = a ∧ col k = b then val k else 0) * z b) =
      if row k = a then val k * z (col k) else 0 := by
  by_cases hrow : row k = a
  · simp only [hrow, true_and, if_true]
    rw [Finset.sum_eq_single (col k)]
    · simp
    · intro b _ hb
      simp [show col k ≠ b from fun h => hb h.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ (col k))).elim
  · simp only [if_neg hrow]
    exact Finset.sum_eq_zero (fun b _ => by simp [hrow])

variable [Fintype K]

/-- Entry `a` of `M z` when `M` is the sparse matrix `(row, col, val)`. -/
def sparseEval (row col : K → H) (val : K → R) (z : H → R) (a : H) : R :=
  ∑ k : K, if row k = a then val k * z (col k) else 0

/-- Dense matrix induced by summing every triple that lands on `(a, b)`. -/
def toDense (row col : K → H) (val : K → R) (a b : H) : R :=
  ∑ k : K, if row k = a ∧ col k = b then val k else 0

/-- Sparse evaluation is the dense matrix-vector product. -/
theorem sparseEval_eq_dense_mul [Fintype H] (row col : K → H) (val : K → R) (z : H → R) :
    ∀ a : H, sparseEval row col val z a = ∑ b : H, toDense row col val a b * z b := by
  intro a
  unfold sparseEval toDense
  simp_rw [sum_mul]
  rw [← sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact (sum_over_column row col val z a k).symm

/-- Evaluation is linear in the nonzero values. -/
theorem sparseEval_linear_in_val (row col : K → H) (v1 v2 : K → R) (α : R) (z : H → R) (a : H) :
    sparseEval row col (fun k => v1 k + α * v2 k) z a =
      sparseEval row col v1 z a + α * sparseEval row col v2 z a := by
  unfold sparseEval
  have hterm : ∀ k : K,
      (if row k = a then (v1 k + α * v2 k) * z (col k) else 0) =
        (if row k = a then v1 k * z (col k) else 0) +
          α * (if row k = a then v2 k * z (col k) else 0) := by
    intro k
    by_cases hk : row k = a
    · simp only [hk, if_true]
      ring
    · simp [hk]
  simp_rw [hterm, Finset.sum_add_distrib, mul_sum]

/-- Evaluation is linear in the holographic vector. -/
theorem sparseEval_linear_in_z (row col : K → H) (val : K → R) (z1 z2 : H → R) (α : R) (a : H) :
    sparseEval row col val (fun b => z1 b + α * z2 b) a =
      sparseEval row col val z1 a + α * sparseEval row col val z2 a := by
  unfold sparseEval
  have hterm : ∀ k : K,
      (if row k = a then val k * (z1 (col k) + α * z2 (col k)) else 0) =
        (if row k = a then val k * z1 (col k) else 0) +
          α * (if row k = a then val k * z2 (col k) else 0) := by
    intro k
    by_cases hk : row k = a
    · simp only [hk, if_true]
      ring
    · simp [hk]
  simp_rw [hterm, Finset.sum_add_distrib, mul_sum]

end VerifiedFractal.SparseMatrixHolography

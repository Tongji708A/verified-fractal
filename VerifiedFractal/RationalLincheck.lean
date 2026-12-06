import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
Holographic lincheck from Fractal (Chiesa, Ojha, Spooner, EUROCRYPT 2020).

The check `∑ a : H, r a * (M z) a` reads every row of an `H × H` matrix.
Swapping that sum with the `K` triples collapses each row indicator to one
`|K|`-size sum. Off the poles `(z1 - row k) * (z2 - col k)` is a unit.
-/

open Finset BigOperators

namespace VerifiedFractal.RationalLincheck

section Holographic

variable {K H R : Type} [CommRing R]

lemma mul_sum (c : R) (s : Finset K) (f : K → R) :
    c * ∑ k ∈ s, f k = ∑ k ∈ s, c * f k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => simp only [Finset.sum_cons hk, mul_add, ih]

lemma sum_comm (s : Finset K) (t : Finset H) (f : K → H → R) :
    (∑ k ∈ s, ∑ a ∈ t, f k a) = ∑ a ∈ t, ∑ k ∈ s, f k a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih =>
    simp only [Finset.sum_cons hk, ih, ← Finset.sum_add_distrib]

variable [Fintype H] [DecidableEq H]

/-- The `H`-sum of a row indicator retains only the triple's own row. -/
lemma sum_row_indicator (row : K → H) (g : H → R) (c : R) (k : K) :
    (∑ a : H, g a * (if row k = a then c else 0)) = g (row k) * c := by
  rw [Finset.sum_eq_single (row k)]
  · simp
  · intro a _ ha
    simp [show row k ≠ a from fun h => ha h.symm]
  · intro hnot
    exact (hnot (Finset.mem_univ (row k))).elim

variable [Fintype K]

/-- Push the random row scalar through the sparse matrix-vector sum. -/
lemma lincheck_expand (row col : K → H) (val : K → R) (z r : H → R) :
    (∑ a : H, r a * ∑ k : K, (if row k = a then val k * z (col k) else 0)) =
      ∑ a : H, ∑ k : K, r a * (if row k = a then val k * z (col k) else 0) := by
  refine Finset.sum_congr rfl ?_
  intro a _
  exact mul_sum (r a) Finset.univ
    (fun k => if row k = a then val k * z (col k) else 0)

/--
Swap `∑ a : H` with `∑ k : K`. Each triple survives on exactly one row,
so the `|H|`-row lincheck is the `|K|`-size sum
`∑ k, val k * r (row k) * z (col k)`.
-/
theorem holographic_lincheck_sum_over_K
    (row col : K → H) (val : K → R) (z r : H → R) :
    (∑ a : H, r a * ∑ k : K, (if row k = a then val k * z (col k) else 0)) =
      ∑ k : K, val k * r (row k) * z (col k) := by
  rw [lincheck_expand]
  rw [← sum_comm Finset.univ Finset.univ
    (fun k a => r a * (if row k = a then val k * z (col k) else 0))]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [sum_row_indicator row r (val k * z (col k)) k]
  ring

end Holographic

section Poles

variable {R : Type} [CommRing R]

/--
Clearing a unit denominator `(z1 - r_k) * (z2 - c_k)` returns the
numerator term `val_k * num_k`.
-/
theorem cleared_denom_entry_identity
    (val_k num_k z1 z2 r_k c_k inv_k : R)
    (hunit : ((z1 - r_k) * (z2 - c_k)) * inv_k = 1) :
    val_k * (inv_k * num_k) * ((z1 - r_k) * (z2 - c_k)) = val_k * num_k := by
  calc
    val_k * (inv_k * num_k) * ((z1 - r_k) * (z2 - c_k))
        = val_k * num_k * (((z1 - r_k) * (z2 - c_k)) * inv_k) := by ring
    _ = val_k * num_k * 1 := by rw [hunit]
    _ = val_k * num_k := by ring

/--
If `z1` misses every row index and `z2` misses every column index, each
factor is a unit, hence so is their product.
-/
theorem pole_free_product_unit
    (z1 z2 r_k c_k u1 u2 : R)
    (h1 : (z1 - r_k) * u1 = 1) (h2 : (z2 - c_k) * u2 = 1) :
    ((z1 - r_k) * (z2 - c_k)) * (u1 * u2) = 1 := by
  calc
    ((z1 - r_k) * (z2 - c_k)) * (u1 * u2)
        = ((z1 - r_k) * u1) * ((z2 - c_k) * u2) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := by ring

/-- A challenge that lands on a row index makes that denominator zero. -/
theorem pole_hit_zero_denominator
    (z1 z2 r_k c_k : R) (hhit : z1 = r_k) :
    (z1 - r_k) * (z2 - c_k) = (0 : R) := by
  rw [hhit]
  ring

end Poles

end VerifiedFractal.RationalLincheck

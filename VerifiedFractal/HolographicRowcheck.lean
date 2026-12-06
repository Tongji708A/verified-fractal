import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Fractal's R1CS Hadamard rowcheck (Chiesa–Ojha–Spooner, EUROCRYPT 2020)
and one recursive proof-carrying-data step.

The vanishing polynomial `∏ h ∈ H, (X - h)` is zero on the domain `H`,
so the identity `Az · Bz - Cz = Z_H · Q` forces `Az a * Bz a = Cz a`
at every row `a ∈ H`. Three matrix lincheck claims batch under any
scalars. A PCD chain stays valid when a proven prefix is joined to a
proven suffix. Off the vanishing set, a unit inverse recovers `Q`.
-/

open Finset BigOperators

namespace VerifiedFractal.HolographicRowcheck

section Rowcheck

variable {R : Type} [CommRing R]

/-- The product `(a - h)` over a domain that contains `a` vanishes. -/
lemma vanish_on_domain (H : Finset R) {a : R} (ha : a ∈ H) :
    (∏ h ∈ H, (a - h)) = 0 := by
  classical
  rw [← Finset.mul_prod_erase _ (fun h => a - h) ha]
  simp [sub_self, zero_mul]

/--
If `Az · Bz - Cz` factors through the vanishing polynomial of `H`,
every domain point satisfies the Hadamard row `Az a * Bz a = Cz a`.
-/
theorem fractal_rowcheck_soundness
    (H : Finset R) (Az Bz Cz Q : R → R)
    (hpoly : ∀ x : R, Az x * Bz x - Cz x = (∏ h ∈ H, (x - h)) * Q x)
    {a : R} (ha : a ∈ H) :
    Az a * Bz a = Cz a := by
  have hdiff : Az a * Bz a - Cz a = 0 := by
    rw [hpoly a, vanish_on_domain H ha, zero_mul]
  exact sub_eq_zero.mp hdiff

/-- Three independent lincheck equalities survive any scalar batching. -/
theorem fractal_three_matrix_lincheck_batch
    (claimA rhsA claimB rhsB claimC rhsC αA αB αC : R)
    (hA : claimA = rhsA) (hB : claimB = rhsB) (hC : claimC = rhsC) :
    αA * claimA + αB * claimB + αC * claimC =
      αA * rhsA + αB * rhsB + αC * rhsC := by
  rw [hA, hB, hC]

/--
Where `Z_H z` is a unit with right inverse `inv_Z`, the quotient in
`Az z * Bz z - Cz z = Z_H z * Q z` equals `inv_Z * (Az z * Bz z - Cz z)`.
-/
theorem vanish_coset_unit_transfer
    (Az Bz Cz Q : R → R) (Z_H : R → R) (z inv_Z : R)
    (hunit : Z_H z * inv_Z = 1)
    (hdiv : Az z * Bz z - Cz z = Z_H z * Q z) :
    Q z = inv_Z * (Az z * Bz z - Cz z) := by
  have hcomm : inv_Z * Z_H z = 1 := by
    rw [mul_comm, hunit]
  calc
    Q z = 1 * Q z := by rw [one_mul]
    _ = (inv_Z * Z_H z) * Q z := by rw [hcomm]
    _ = inv_Z * (Z_H z * Q z) := by rw [mul_assoc]
    _ = inv_Z * (Az z * Bz z - Cz z) := by rw [← hdiv]

end Rowcheck

section PCD

variable {State : Type}

/-- PCD chain: each consecutive pair of states satisfies `stepOk`. -/
def validChain (stepOk : State → State → Prop) : State → List State → Prop
  | _, [] => True
  | s, s' :: rest => stepOk s s' ∧ validChain stepOk s' rest

lemma validChain_nil (stepOk : State → State → Prop) (s : State) :
    validChain stepOk s [] := by
  trivial

lemma validChain_cons
    (stepOk : State → State → Prop) (s s' : State) (rest : List State) :
    validChain stepOk s (s' :: rest) ↔
      stepOk s s' ∧ validChain stepOk s' rest := by
  rfl

/--
Append preservation for a recursive PCD predicate.
A chain `s0` through `l1` ending at `s_mid`, together with a chain
from `s_mid` through `l2`, is a chain `s0` through `l1 ++ s_mid :: l2`.
-/
theorem recursive_pcd_predicate_step
    (stepOk : State → State → Prop) (s0 s_mid : State) (l1 l2 : List State)
    (hprefix : validChain stepOk s0 (l1 ++ [s_mid]))
    (hsuffix : validChain stepOk s_mid l2) :
    validChain stepOk s0 (l1 ++ s_mid :: l2) := by
  induction l1 generalizing s0 with
  | nil =>
    rw [List.nil_append] at hprefix ⊢
    exact ⟨hprefix.1, hsuffix⟩
  | cons head tail ih =>
    rw [List.cons_append] at hprefix ⊢
    exact ⟨hprefix.1, ih head hprefix.2⟩

end PCD

end VerifiedFractal.HolographicRowcheck

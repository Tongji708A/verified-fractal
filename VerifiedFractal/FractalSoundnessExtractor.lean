import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
Extractors for Fractal batching (Chiesa, Ojha, Spooner, EUROCRYPT 2020).

Vanishing at unit-separated challenges forces every coefficient to zero.
The sumcheck mean is the degree-zero case. In a product ring the gap can
be a zero-divisor, and that cancellation step fails.
-/

namespace VerifiedFractal.FractalSoundnessExtractor

section Extract

variable {R : Type} [CommRing R]

/-- Left-multiply a zero product by a unit inverse of the first factor. -/
lemma unit_diff_cancel (inv d x : R) (hzero : d * x = 0) (hunit : inv * d = 1) :
    x = 0 := by
  calc
    x = 1 * x := by ring
    _ = (inv * d) * x := by rw [hunit]
    _ = inv * (d * x) := by ring
    _ = inv * 0 := by rw [hzero]
    _ = 0 := by ring

/-- Affine claims at a unit gap force both coefficients to vanish. -/
theorem fractal_two_claim_extract
    (c0 c1 η1 η2 inv : R)
    (h1 : c0 + η1 * c1 = 0)
    (h2 : c0 + η2 * c1 = 0)
    (hunit : inv * (η1 - η2) = 1) :
    c1 = 0 ∧ c0 = 0 := by
  have hdiff : (η1 - η2) * c1 = 0 := by
    calc
      (η1 - η2) * c1 = (c0 + η1 * c1) - (c0 + η2 * c1) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hc1 : c1 = 0 := unit_diff_cancel inv (η1 - η2) c1 hdiff hunit
  refine ⟨hc1, ?_⟩
  calc
    c0 = c0 + η1 * c1 := by rw [hc1]; ring
    _ = 0 := h1

/-- First-order relation after cancelling a unit gap `ηa - ηb`. -/
lemma vandermonde_reduce
    (c0 c1 c2 ηa ηb inv : R)
    (ha : c0 + ηa * c1 + ηa ^ 2 * c2 = 0)
    (hb : c0 + ηb * c1 + ηb ^ 2 * c2 = 0)
    (hunit : inv * (ηa - ηb) = 1) :
    c1 + (ηa + ηb) * c2 = 0 := by
  have hdiff : (ηa - ηb) * (c1 + (ηa + ηb) * c2) = 0 := by
    calc
      (ηa - ηb) * (c1 + (ηa + ηb) * c2)
          = (c0 + ηa * c1 + ηa ^ 2 * c2) - (c0 + ηb * c1 + ηb ^ 2 * c2) := by ring
      _ = 0 - 0 := by rw [ha, hb]
      _ = 0 := by ring
  exact unit_diff_cancel inv (ηa - ηb) (c1 + (ηa + ηb) * c2) hdiff hunit

/-- Quadratic claims at three pairwise unit gaps extract every coefficient. -/
theorem fractal_three_claim_extract
    (c0 c1 c2 η1 η2 η3 inv12 inv13 inv23 : R)
    (h1 : c0 + η1 * c1 + η1 ^ 2 * c2 = 0)
    (h2 : c0 + η2 * c1 + η2 ^ 2 * c2 = 0)
    (h3 : c0 + η3 * c1 + η3 ^ 2 * c2 = 0)
    (u12 : inv12 * (η1 - η2) = 1)
    (u13 : inv13 * (η1 - η3) = 1)
    (u23 : inv23 * (η2 - η3) = 1) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have r12 : c1 + (η1 + η2) * c2 = 0 :=
    vandermonde_reduce c0 c1 c2 η1 η2 inv12 h1 h2 u12
  have r23 : c1 + (η2 + η3) * c2 = 0 :=
    vandermonde_reduce c0 c1 c2 η2 η3 inv23 h2 h3 u23
  have hgap : (η1 - η3) * c2 = 0 := by
    calc
      (η1 - η3) * c2 = (c1 + (η1 + η2) * c2) - (c1 + (η2 + η3) * c2) := by ring
      _ = 0 - 0 := by rw [r12, r23]
      _ = 0 := by ring
  have hc2 : c2 = 0 := unit_diff_cancel inv13 (η1 - η3) c2 hgap u13
  have hc1 : c1 = 0 := by
    calc
      c1 = c1 + (η1 + η2) * c2 := by rw [hc2]; ring
      _ = 0 := r12
  have hc0 : c0 = 0 := by
    calc
      c0 = c0 + η1 * c1 + η1 ^ 2 * c2 := by rw [hc1, hc2]; ring
      _ = 0 := h1
  exact ⟨hc2, hc1, hc0⟩

/-- A unit domain size recovers the degree-zero sumcheck constant. -/
theorem fractal_sumcheck_mean_extract
    (K_card : ℕ) (c0 S inv_K : R)
    (hsum : (K_card : R) * c0 = S)
    (hunit : inv_K * (K_card : R) = 1) :
    c0 = inv_K * S := by
  calc
    c0 = 1 * c0 := by ring
    _ = (inv_K * (K_card : R)) * c0 := by rw [hunit]
    _ = inv_K * ((K_card : R) * c0) := by ring
    _ = inv_K * S := by rw [hsum]

end Extract

/-- `(1, 0)` and `(0, 1)` are nonzero zero-divisors of `ℤ × ℤ`. -/
theorem fractal_nonunit_obstruction :
    ((1, 0) : ℤ × ℤ) * (0, 1) = 0 ∧
      ((1, 0) : ℤ × ℤ) ≠ 0 ∧ ((0, 1) : ℤ × ℤ) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rfl
  · decide
  · decide

end VerifiedFractal.FractalSoundnessExtractor

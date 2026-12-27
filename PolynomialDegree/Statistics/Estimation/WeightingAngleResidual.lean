module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleMoments

@[expose] public section

/-! # A finite trigonometric identity for the dual density

Pair the two adjacent mode equations. At a partial sum only its final
odd frequency survives. The choice of angle makes the terminal sine
equal to one.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

/-- The cosine series through the highest constrained frequency. -/
def density (K : ℕ) (θ : ℝ) := 1 + 2 * ∑ k ∈ Finset.range K,
  (oddMoment (angle K) k * Real.cos ((4 * (k : ℝ) + 2) * θ) +
    evenMoment (angle K) (k + 1) * Real.cos ((4 * (k : ℝ) + 4) * θ))

theorem terminal_pos (K : ℕ) : 0 < (-1 : ℝ) ^ K * evenMoment (angle K) K := by
  have pos (k : ℕ) (le : k ≤ K) : 0 < (-1 : ℝ) ^ k * evenMoment (angle K) k := by
    induction k with
    | zero => simp [evenMoment]
    | succ k ih =>
      obtain ⟨al, au, bl, bu⟩ := pair_bounds le
      have ca := cos_pos_of_mem_Ioo (x := leftFreq k * angle K)
        ⟨by linarith [pi_pos], au⟩
      have cb := cos_pos_of_mem_Ioo (x := rightFreq k * angle K)
        ⟨by linarith [pi_pos], bu⟩
      have sa := sinc_pos (x := leftFreq k * angle K) (by rw [abs_of_pos al]; linarith [pi_pos])
      have sb := sinc_pos (x := rightFreq k * angle K) (by rw [abs_of_pos bl]; linarith [pi_pos])
      have p := mul_pos (div_pos (mul_pos (mul_pos (left_pos k) sa) cb)
        (mul_pos (mul_pos (right_pos k) sb) ca)) (ih (by omega))
      rw [evenMoment, pow_succ]
      convert p using 1
      ring
  exact pos K le_rfl

private def term (δ x n : ℝ) :=
  sin (x - δ) * cos (n * (phase δ + x)) - sin (x + δ) * cos (n * (phase δ - x))

private theorem term_eq (δ x n : ℝ) :
    term δ x n = sin (n * phase δ - δ) * cos ((n + 1) * x) -
      sin (n * phase δ + δ) * cos ((n - 1) * x) := by
  unfold term
  rw [mul_add, mul_sub, add_mul, sub_mul, one_mul]
  simp only [sin_add, sin_sub, cos_add, cos_sub]
  ring

private theorem term_middle (δ x : ℝ) (k : ℕ) :
    term δ x (4 * (k : ℝ) + 2) =
      (-1 : ℝ) ^ k * cos (rightFreq k * δ) * cos (rightFreq k * x) -
      (-1 : ℝ) ^ k * cos (leftFreq k * δ) * cos (leftFreq k * x) := by
  let n := 4 * (k : ℝ) + 2
  have l : n * phase δ + δ = k * π - (leftFreq k * δ - π / 2) := by
    unfold phase leftFreq n
    ring
  have r : n * phase δ - δ = k * π - (rightFreq k * δ - π / 2) := by
    unfold phase rightFreq n
    ring
  change term δ x n = _
  rw [term_eq, l, r, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub, sin_sub_pi_div_two,
    sin_sub_pi_div_two, show n + 1 = rightFreq k by unfold n rightFreq; ring,
    show n - 1 = leftFreq k by unfold n leftFreq; ring]
  ring

private theorem term_next (δ x : ℝ) (k : ℕ) :
    term δ x (4 * (k : ℝ) + 4) =
      -((-1 : ℝ) ^ (k+1) * sin (leftFreq (k+1) * δ) * cos (leftFreq (k+1) * x)) -
      (-1 : ℝ) ^ k * sin (rightFreq k * δ) * cos (rightFreq k * x) := by
  let n := 4 * (k : ℝ) + 4
  have l : n * phase δ + δ = ((k+1 : ℕ) : ℝ) * π - rightFreq k * δ := by
    unfold phase rightFreq n
    push_cast
    ring
  have r : n * phase δ - δ = ((k+1 : ℕ) : ℝ) * π - leftFreq (k+1) * δ := by
    unfold phase leftFreq n
    push_cast
    ring
  change term δ x n = _
  rw [term_eq, l, r, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub,
    show n + 1 = leftFreq (k+1) by unfold n leftFreq; push_cast; ring,
    show n - 1 = rightFreq k by unfold n rightFreq; ring, pow_succ]
  ring

private def partialDensity (K n : ℕ) (θ : ℝ) := 1 + 2 * ∑ k ∈ Finset.range n,
  (oddMoment (angle K) k * cos ((4 * (k : ℝ) + 2) * θ) +
    evenMoment (angle K) (k + 1) * cos ((4 * (k : ℝ) + 4) * θ))

private def residue (K n : ℕ) (x : ℝ) :=
  sin (x - angle K) * partialDensity K n (phase (angle K) + x) -
    sin (x + angle K) * partialDensity K n (phase (angle K) - x)

private theorem residue_eq {K n : ℕ} (le : n ≤ K) (x : ℝ) :
    residue K n x =
      -2 * ((-1 : ℝ) ^ n * evenMoment (angle K) n) *
        sin (leftFreq n * angle K) * cos (leftFreq n * x) := by
  induction n with
  | zero =>
    simp [residue, partialDensity, leftFreq, evenMoment, sin_sub, sin_add]
    ring
  | succ n ih =>
    have step : residue K (n+1) x = residue K n x +
        2 * (oddMoment (angle K) n * term (angle K) x (4 * n + 2) +
          evenMoment (angle K) (n+1) * term (angle K) x (4 * n + 4)) := by
      unfold residue partialDensity term
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [step, ih (by omega), term_middle, term_next]
    obtain ⟨a, b⟩ := pair_recurrence le
    linear_combination -2 * (-1 : ℝ) ^ n * cos (leftFreq n * x) * a -
      2 * (-1 : ℝ) ^ n * cos (rightFreq n * x) * b

theorem density_residual (K : ℕ) (x : ℝ) :
    sin (x - angle K) * density K (phase (angle K) + x) -
      sin (x + angle K) * density K (phase (angle K) - x) =
        -2 * ((-1 : ℝ) ^ K * evenMoment (angle K) K) * cos ((4 * (K : ℝ) + 1) * x) := by
  have eq := residue_eq (K := K) le_rfl x
  rw [left_terminal K, sin_pi_div_two, mul_one] at eq
  exact eq

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

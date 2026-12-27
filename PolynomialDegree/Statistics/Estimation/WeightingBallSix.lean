module

public import PolynomialDegree.Statistics.Estimation.WeightingBallData

@[expose] public section

/-! # The sixth-degree lower bound

Three values of the squared coordinate on the maximizing circle suffice
to kill the first variation of every odd polynomial through degree five.
Averaging over both global signs and both draw orders removes all even
degrees and permits different answers on the two draws.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

namespace EuclideanBall

/-- Deviation in the total predictor from the best linear rule. -/
def increment (Q : Rule) (i : Bool) (v : ℝ) := 3 * answer Q i v - 3 / 2 * v

def direction (Q : Rule) (s t : ℝ) :=
  ((s - t) * increment Q false (t / 3 + s) + (-s - t) * increment Q true (t / 3 - s)) / 2

/-- Negative first variation is necessary for strict improvement on
the circle, since the remaining quadratic term is nonnegative. -/
theorem negative {Q : Rule} {s t : ℝ} (circle : s ^ 2 + t ^ 2 = 1)
    (improve : risk Q (point s t) < 1 / 4) : direction Q s t < 0 := by
  have eq : 9 * risk Q (point s t) = 9 / 4 + 3 * direction Q s t +
      (increment Q false (t / 3 + s) ^ 2 + increment Q true (t / 3 - s) ^ 2) / 2 := by
    rw [risk_answers]
    simp [point, direction, increment]
    linear_combination 9 / 4 * circle
  linarith [sq_nonneg (increment Q false (t / 3 + s)),
    sq_nonneg (increment Q true (t / 3 - s))]

/-- Symmetrization to the odd part of a common correction. -/
def centered (Q : Rule) (v : ℝ) :=
  (increment Q false v - increment Q false (-v) +
    increment Q true v - increment Q true (-v)) / 4

theorem centered_variation (Q : Rule) (s t : ℝ) :
    variation (centered Q) s t =
      (direction Q s t + direction Q (-s) t + direction Q s (-t) + direction Q (-s) (-t)) / 4 := by
  unfold variation centered direction
  ring_nf

def oddFive (a b c v : ℝ) := a * v + b * v ^ 3 + c * v ^ 5

theorem centered_six {Q : Rule} (hQ : polynomialRule Q 6) :
    ∃ a b c, centered Q = oddFive a b c := by
  obtain ⟨u, hu⟩ := hQ false
  obtain ⟨v, hv⟩ := hQ true
  refine ⟨3 / 2 * (u 1 + v 1 - 1), 3 / 2 * (u 3 + v 3), 3 / 2 * (u 5 + v 5), ?_⟩
  funext x
  simp [centered, increment, hu, hv, oddFive, Fin.sum_univ_succ]
  ring

theorem variation_five (a b c : ℝ) {s t : ℝ} (circle : s ^ 2 + t ^ 2 = 1) :
    variation (oddFive a b c) s t =
      a * ((4 * s ^ 2 - 1) / 3) +
      b * ((44 * s ^ 4 - 16 * s ^ 2 - 1) / 27) +
      c * ((304 * s ^ 6 + 12 * s ^ 4 - 72 * s ^ 2 - 1) / 243) := by
  unfold variation oddFive
  linear_combination (-a / 3 - b * (17 * s ^ 2 + t ^ 2 + 1) / 27 -
    c * (61 * s ^ 4 + 73 * s ^ 2 + t ^ 4 + t ^ 2 * (74 * s ^ 2 + 1) + 1) / 243) * circle

/-- The first variation vanishes after averaging the three tested
squared radii. -/
theorem three_tests (a b c : ℝ) :
    567 / 1364 * variation (oddFive a b c) 0 1 +
    2888 / 5115 * variation (oddFive a b c) (√(31 / 76)) (√(45 / 76)) +
    13 / 660 * variation (oddFive a b c) 1 0 = 0 := by
  have sq : (√(31 / 76)) ^ 2 = 31 / 76 := sq_sqrt (by norm_num)
  have mid : (√(31 / 76)) ^ 2 + (√(45 / 76)) ^ 2 = 1 := by
    rw [sq, sq_sqrt (by norm_num)]
    norm_num
  rw [variation_five a b c (s := 0) (t := 1) (by norm_num),
    variation_five a b c mid,
    variation_five a b c (s := 1) (t := 0) (by norm_num)]
  rw [show (√(31 / 76)) ^ 4 = (31 / 76) ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq],
    show (√(31 / 76)) ^ 6 = (31 / 76) ^ 3 by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, sq], sq]
  ring

/-- It suffices that the averaged odd part is a quintic. The even
part can be arbitrary, and all witnesses lie on the sphere. -/
theorem oddFive_lower (Q : Rule) (a b c : ℝ) (hQ : centered Q = oddFive a b c) :
    ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ 1 / 4 ≤ risk Q x := by
  by_contra! fail
  have improve (s t : ℝ) (circle : s ^ 2 + t ^ 2 = 1) : direction Q s t < 0 :=
    negative circle (fail _ (on_sphere circle).1 (on_sphere circle).2)
  have neg (s t : ℝ) (circle : s ^ 2 + t ^ 2 = 1) : variation (oddFive a b c) s t < 0 := by
    rw [← hQ, centered_variation]
    linarith [improve s t circle, improve (-s) t (by simpa using circle),
      improve s (-t) (by simpa using circle), improve (-s) (-t) (by simpa using circle)]
  have mid : (√(31 / 76)) ^ 2 + (√(45 / 76)) ^ 2 = 1 := by
    rw [sq_sqrt (by norm_num), sq_sqrt (by norm_num)]
    norm_num
  linarith only [three_tests a b c, neg 0 1 (by norm_num), neg _ _ mid, neg 1 0 (by norm_num)]

theorem sixLower : SixLower := by
  intro Q hQ
  obtain ⟨a, b, c, h⟩ := centered_six hQ
  exact oddFive_lower Q a b c h

theorem weighting_six (w : Weights) : polynomialRule (weighting w) 6 := by
  intro i
  refine ⟨![0, ∑ j, w i j, 0, 0, 0, 0, 0], fun t => ?_⟩
  simp [answer, weighting, Fin.sum_univ_succ, Finset.sum_mul]

theorem linear_ball : LinearValue domain (1 / 4) := by
  refine ⟨⟨weights (1 / 2), base_upper⟩, fun w => ?_⟩
  obtain ⟨x, hx, _, h⟩ := sixLower _ (weighting_six w)
  exact ⟨x, hx, h⟩

end EuclideanBall

end PolynomialDegree.Statistics.Estimation.CoupledDraws

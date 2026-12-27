module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleClassification
public import PolynomialDegree.Statistics.Estimation.WeightingAngleCoefficientStatement

@[expose] public section

/-! # The full coefficient range, including zero and both tails

Changing the sign of the hidden coordinate leaves both observations
unchanged. At zero, the independent signs of the two visible sites
give the exact lower bound. On the tails, the two hidden poles do.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {b δ : ℝ} {d : ℕ}

theorem total_risk_eq (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) :
    totalRisk b Q x =
      ((answer Q false (x 0) - (x 0 + x 1 + b * x 2)) ^ 2 +
       (answer Q true (x 1) - (x 0 + x 1 + b * x 2)) ^ 2) / 2 := by
  have obs (i : Bool) : Q i (fun j => x j) = answer Q i (x (site i)) := by
    unfold answer
    congr 1
    funext j
    rw [Finset.mem_singleton.mp j.2]
  simp only [totalRisk, samplingError, expectation, obs]
  simp [site, uniformVec, Fin.sum_univ_three]
  ring

theorem sphere_in {x : Fin 3 → ℝ} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2) :
    x ∈ squaresIn domain := ⟨fun _ => sq_nonneg _, h.le⟩

theorem sign_floor (b : ℝ) (Q : Rule) :
    ∃ x ∈ squaresIn domain, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 ∧ 1 ≤ totalRisk b Q x := by
  by_contra! bad
  have high (u v : ℝ) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1) :
      ((answer Q false u - (u + v)) ^ 2 + (answer Q true v - (u + v)) ^ 2) / 2 < 1 := by
    let x := ![u, v, (0 : ℝ)]
    have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 := by norm_num [x, hu, hv]
    simpa [total_risk_eq, x] using bad x (sphere_in h) h


  have neg : (-1 : ℝ)^2 = 1 := by norm_num
  have pos : (1 : ℝ)^2 = 1 := one_pow _
  linarith only [high 1 1 pos pos, high 1 (-1) pos neg, high (-1) 1 neg pos,
    high (-1) (-1) neg neg, sq_nonneg (answer Q false 1 - 1),
    sq_nonneg (answer Q false (-1) + 1), sq_nonneg (answer Q true 1 - 1),
    sq_nonneg (answer Q true (-1) + 1)]

theorem zero_optimal : OptimalLine 0 1 1 := by
  refine ⟨fun x hx => ?_, sign_floor 0⟩
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
  rw [total_risk_eq]
  simp only [answer, line]
  linarith only [h, sq_nonneg (x 2)]

theorem tail_optimal (hb : 2 ≤ b ^ 2) : OptimalLine b 2 (2 * b ^ 2) := by
  constructor
  · intro x hx
    have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2 := hx.2
    rw [total_risk_eq]
    simp only [answer, line]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg b),
      mul_le_mul_of_nonneg_right hb (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))),
      sq_nonneg (x 0 + x 1)]
  · intro Q
    by_contra! bad
    have high (z : ℝ) (hz : z ^ 2 = 2) :
        ((answer Q false 0 - b * z) ^ 2 + (answer Q true 0 - b * z) ^ 2) / 2 < 2*b^2 := by
      let x := ![0, 0, z]
      have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2 := by norm_num [x, hz]
      simpa [total_risk_eq, x] using bad x (sphere_in h) h


    have hz : (√2 : ℝ)^2 = 2 := sq_sqrt (by norm_num)
    linarith only [high (√2) hz, high (-√2) (by rw [neg_sq, hz]),
      sq_nonneg (answer Q false 0), sq_nonneg (answer Q true 0),
      congrArg (fun t => b ^ 2 * t) hz]

def orient (b : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, if 0 ≤ b then x 2 else -x 2]

theorem orient_sq (b : ℝ) (x : Fin 3 → ℝ) :
    orient b x 0 ^ 2 + orient b x 1 ^ 2 + orient b x 2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp only [orient, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  split <;> simp

theorem orient_mem (b : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ squaresIn domain) :
    orient b x ∈ squaresIn domain :=
  ⟨fun _ => sq_nonneg _, (orient_sq b x).trans_le hx.2⟩

theorem total_to_angle (he : hidden δ = |b|) (Q : Rule) (x : Fin 3 → ℝ) :
    totalRisk b Q x = loss δ Q (orient b x) := by
  rw [total_risk_eq, loss_eq]
  by_cases h : 0 ≤ b
  · simp [orient, h, target, he, abs_of_nonneg]
  · simp [orient, h, target, he, abs_of_neg (lt_of_not_ge h)]

theorem angle_to_total (he : hidden δ = |b|) (Q : Rule) (x : Fin 3 → ℝ) :
    loss δ Q x = totalRisk b Q (orient b x) := by
  rw [total_risk_eq, loss_eq]
  by_cases h : 0 ≤ b
  · simp [orient, h, target, he, abs_of_nonneg]
  · simp [orient, h, target, he, abs_of_neg (lt_of_not_ge h)]


theorem optimal_transfer (he : hidden δ = |b|) :
    OptimalLine b (1 + tan δ) ((1 + tan δ)^2) ↔ LinearOptimal δ := by
  constructor
  · rintro ⟨upper, lower⟩
    constructor
    · intro x hx
      rw [angle_to_total he]
      exact upper _ (orient_mem b hx)
    · intro Q
      obtain ⟨x, hx, eq, bot⟩ := lower Q
      exact ⟨orient b x, orient_mem b hx, (orient_sq b x).trans eq,
        bot.trans_eq (total_to_angle he Q x)⟩
  · rintro ⟨upper, lower⟩
    constructor
    · intro x hx
      rw [total_to_angle he]
      exact upper _ (orient_mem b hx)
    · intro Q
      obtain ⟨x, hx, eq, bot⟩ := lower Q
      exact ⟨orient b x, orient_mem b hx, (orient_sq b x).trans eq,
        bot.trans_eq (angle_to_total he Q x)⟩

theorem first_transfer (he : hidden δ = |b|) (g : FirstGain d δ) :
    TotalThreshold b (1 + tan δ) ((1 + tan δ)^2) d := by
  obtain ⟨poly, ⟨upper, lower⟩, uniq, ⟨P, E, deg, common, strict, better⟩⟩ := g
  refine ⟨poly, ?_, ?_, ?_, P, E, deg, common, strict, ?_⟩
  · intro x hx
    rw [total_to_angle he]
    exact upper _ (orient_mem b hx)
  · intro Q pd
    obtain ⟨x, hx, eq, bot⟩ := lower Q pd
    exact ⟨orient b x, orient_mem b hx, (orient_sq b x).trans eq,
      bot.trans_eq (angle_to_total he Q x)⟩
  · intro Q pd ne
    by_contra! fail
    apply ne
    apply uniq Q pd
    intro x hx eq
    rw [angle_to_total he]
    exact fail _ (orient_mem b hx) ((orient_sq b x).trans eq)
  · intro x hx
    rw [total_to_angle he]
    exact better _ (orient_mem b hx)


theorem coefficient_angle (hp : 0 < b^2) (hb : b^2 < 2) :
    arctan (b^2 / 2) ∈ Set.Ioo 0 (π / 4) := by
  refine ⟨arctan_pos.mpr (by linarith), ?_⟩
  rw [← arctan_one, arctan_lt_arctan_iff]
  linarith

theorem hidden_arctan (b : ℝ) : hidden (arctan (b^2/2)) = |b| := by
  rw [hidden, tan_arctan, show 2 * (b^2/2) = b^2 by ring, sqrt_sq_eq_abs]

theorem total_classification : TotalClassification := by
  intro b
  refine ⟨by rintro rfl; exact zero_optimal, tail_optimal, ?_⟩
  intro hp hb
  have hd := coefficient_angle hp hb
  obtain ⟨opt, split, gain⟩ := degree_classification _ hd
  have he := hidden_arctan b
  refine ⟨?_, split, ?_⟩
  · simpa only [tan_arctan] using (optimal_transfer he).trans opt
  · intro h m r band
    simpa only [tan_arctan] using first_transfer he (gain h m r band)

theorem every_odd_total (m : ℕ) (hm : 0 < m) :
    ∃ b : ℝ, 0 < b ∧ b^2 < 2 ∧ TotalThreshold b (1 + b^2/2) ((1 + b^2/2)^2) (2*m+2) := by
  obtain ⟨δ, hd, g⟩ := every_odd_degree m hm
  have c := tan_positive hd
  have h : tan δ < 1 := by
    rw [← arctan_lt_arctan_iff, arctan_one, arctan_tan
      (by linarith [hd.1, pi_pos]) (by linarith [hd.2, pi_pos])]
    exact hd.2
  have eq : hidden δ ^ 2 = 2 * tan δ := sq_sqrt (by positivity)
  have pos : 0 < hidden δ := by unfold hidden; positivity
  refine ⟨hidden δ, pos, by linarith, ?_⟩
  rw [eq, show 2 * tan δ / 2 = tan δ by ring]
  exact first_transfer (abs_of_pos pos).symm g

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

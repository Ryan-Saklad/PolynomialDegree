module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Nat.Dist
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PolynomialDegree.Statistics.Estimation.WeightingAngleCoefficient
public import PolynomialDegree.Statistics.Estimation.WeightingAngleGap
public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitzAt
public import PolynomialDegree.Statistics.Estimation.WeightingAngleMomentProduct
public import PolynomialDegree.Statistics.Estimation.WeightingBall
public import PolynomialDegree.Statistics.Estimation.WeightingAngle
public import PolynomialDegree.Statistics.Estimation.WeightingAngleUnique

/-! # Solutions: How High a Polynomial Degree Is Needed to Beat Linear Estimation?

All definitions match `Challenge.lean` identically. The private bridge equates the elementary
two-function rule formulation in `PolynomialDegree.Main` with the singleton-panel sampling rules
in `PolynomialDegree.Statistics.Estimation.CoupledDraws`. -/

@[expose] public section

noncomputable section

namespace PolynomialDegree.Main

open Finset Matrix Real

/-! ## Shared definitions (matching Challenge.lean) -/

/-- A decision rule specifies separate real responses for observing `x 0` (`false`) or `x 1` (`true`). -/
abbrev Rule := Bool → ℝ → ℝ

/-- Common scalar linear rule `t ↦ a * t` on both draws. -/
def linearRule (a : ℝ) : Rule := fun _ t => a * t

/-- Closed Euclidean ball `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2`. -/
def inBall (x : Fin 3 → ℝ) : Prop := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 2

/-- Bounding sphere `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2`. -/
def onSphere (x : Fin 3 → ℝ) : Prop := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 2

/-- Expected squared error over the fair coin for estimating the weighted total `x 0 + x 1 + b * x 2`. -/
def totalRisk (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) : ℝ :=
  ((Q false (x 0) - (x 0 + x 1 + b * x 2)) ^ 2 +
   (Q true (x 1) - (x 0 + x 1 + b * x 2)) ^ 2) / 2

/-- Expected squared error over the fair coin for estimating the ordinary mean `(x 0 + x 1 + x 2) / 3`. -/
def meanRisk (Q : Rule) (x : Fin 3 → ℝ) : ℝ :=
  ((Q false (x 0) - (x 0 + x 1 + x 2) / 3) ^ 2 +
   (Q true (x 1) - (x 0 + x 1 + x 2) / 3) ^ 2) / 2

/-- A rule whose response on each draw is a real polynomial of degree at most `k`. -/
def polyRule (Q : Rule) (k : ℕ) : Prop :=
  ∀ i : Bool, ∃ a : Fin (k + 1) → ℝ, ∀ t : ℝ, Q i t = ∑ j, a j * t ^ (j : ℕ)

/-- Linear rule `t ↦ a * t` has worst-case risk `E` on the ball and is minimax among all rules
(already witnessed on the sphere). -/
def OptimalLine (b a E : ℝ) : Prop :=
  (∀ x, inBall x → totalRisk b (linearRule a) x ≤ E) ∧
  ∀ Q : Rule, ∃ x, onSphere x ∧ E ≤ totalRisk b Q x

/-- Linear rule `t ↦ a * t` is the unique minimax polynomial rule through degree `d` even on the
sphere, while a common polynomial of degree at most `d + 1` strictly beats `E` on the whole ball. -/
def TotalThreshold (b a E : ℝ) (d : ℕ) : Prop :=
  polyRule (linearRule a) d ∧
  (∀ x, inBall x → totalRisk b (linearRule a) x ≤ E) ∧
  (∀ Q : Rule, polyRule Q d → ∃ x, onSphere x ∧ E ≤ totalRisk b Q x) ∧
  (∀ Q : Rule, polyRule Q d → Q ≠ linearRule a → ∃ x, onSphere x ∧ E < totalRisk b Q x) ∧
  ∃ (Q : Rule) (e : ℝ), polyRule Q (d + 1) ∧
    (∀ t, Q false t = Q true t) ∧ e < E ∧ ∀ x, inBall x → totalRisk b Q x ≤ e

/-- Exceptional angles `T = π / (4 δ)` equal to an odd integer `h` or `h + 1 / m`. -/
def Exceptional (δ : ℝ) : Prop :=
  (∃ h : ℕ, Odd h ∧ δ = π / (4 * (h : ℝ))) ∨
    ∃ h m : ℕ, Odd h ∧ 0 < m ∧ π / (4 * δ) = h + 1 / (m : ℝ)

/-- Open parameter band `T = π / (4 δ) = h + r` with odd `h`, `0 < r < 2`, and `m = ⌈1 / r⌉`
strictly above `1 / r`. -/
def Band (δ : ℝ) (h m : ℕ) (r : ℝ) : Prop :=
  Odd h ∧ r ∈ Set.Ioo 0 2 ∧ π / (4 * δ) = h + r ∧ 0 < m ∧
    ((m : ℝ) - 1) * r < 1 ∧ 1 < (m : ℝ) * r

/-- Symmetric real Toeplitz matrix `(c |i - j|)_{0 ≤ i, j ≤ n}`. -/
def toeplitz (c : ℕ → ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => c (Nat.dist i.val j.val)

/-- Phase angle `α_j = 2 j (π/4 - δ) - δ`. -/
def turn (δ : ℝ) (j : ℕ) : ℝ := (j : ℝ) * (2 * (π / 4 - δ)) - δ

/-- Determinant pivot `σ_j = sin (2 (j + 1) (π/4 - δ)) * cos (2 j (π/4 - δ))`. -/
def pivot (δ : ℝ) (j : ℕ) : ℝ :=
  sin (2 * ((j : ℝ) + 1) * (π / 4 - δ)) * cos (2 * (j : ℝ) * (π / 4 - δ))

/-- Moment sequence `C_0 = 1`, `C_{j + 1} = tan (α_j) C_j`. -/
def moment (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => tan (turn δ j) * moment δ j

/-- Product of cosine denominators `∏_{j < n} cos α_j`. -/
def denomFactor (δ : ℝ) (n : ℕ) : ℝ := ∏ j ∈ range n, cos (turn δ j)

/-- Triangular product `∏_{i < n} ∏_{j ≤ i} f j = ∏_{k < n} (f k)^{n - k}`. -/
def triangle (f : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, ∏ j ∈ range (i + 1), f j

/-! ## Bridge to PolynomialDegree.Statistics.Estimation.CoupledDraws -/

section Bridge

open PolynomialDegree.Statistics.Estimation
open PolynomialDegree.Statistics.Estimation.CoupledDraws
open PolynomialDegree.Statistics.Estimation.CoupledDraws.EuclideanBall
open PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

private def toLibRule (Q : Rule) : CoupledDraws.Rule :=
  fun i y => Q i (y ⟨site i, Finset.mem_singleton_self _⟩)

private def ofLibRule (Q : CoupledDraws.Rule) : Rule :=
  fun i t => EuclideanBall.answer Q i t

private theorem ofLib_toLib (Q : Rule) : ofLibRule (toLibRule Q) = Q := rfl

private theorem toLib_ofLib (Q : CoupledDraws.Rule) : toLibRule (ofLibRule Q) = Q := by
  funext i y
  change Q i (fun _ => y ⟨site i, Finset.mem_singleton_self _⟩) = Q i y
  congr 1
  funext j
  have hj : j = ⟨site i, Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp j.2)
  rw [hj]

private theorem toLib_linearRule (a : ℝ) : toLibRule (linearRule a) = Angle.line a := rfl

private theorem inBall_iff (x : Fin 3 → ℝ) :
    inBall x ↔ x ∈ squaresIn EuclideanBall.domain :=
  ⟨fun h => ⟨fun _ => sq_nonneg _, h⟩, fun h => h.2⟩

private theorem totalRisk_eq_lib (b : ℝ) (Q : Rule) (x : Fin 3 → ℝ) :
    totalRisk b Q x = Angle.totalRisk b (toLibRule Q) x := by
  rw [Angle.total_risk_eq]
  rfl

private theorem totalRisk_ofLib (b : ℝ) (Q : CoupledDraws.Rule) (x : Fin 3 → ℝ) :
    Angle.totalRisk b Q x = totalRisk b (ofLibRule Q) x := by
  rw [Angle.total_risk_eq]
  rfl

private theorem meanRisk_ofLib (Q : CoupledDraws.Rule) (x : Fin 3 → ℝ) :
    CoupledDraws.risk Q x = meanRisk (ofLibRule Q) x := by
  have obs (i : Bool) : Q i (fun j => x j) = EuclideanBall.answer Q i (x (site i)) := by
    unfold EuclideanBall.answer
    congr 1
    funext j
    rw [Finset.mem_singleton.mp j.2]
  simp only [CoupledDraws.risk, samplingError, expectation, obs, meanRisk, ofLibRule]
  simp [site, uniformVec, Fin.sum_univ_three]
  ring

private theorem meanRisk_eq_lib (Q : Rule) (x : Fin 3 → ℝ) :
    meanRisk Q x = CoupledDraws.risk (toLibRule Q) x := by
  rw [meanRisk_ofLib]
  rfl

private theorem polyRule_iff (Q : Rule) (k : ℕ) :
    polyRule Q k ↔ EuclideanBall.polynomialRule (toLibRule Q) k := Iff.rfl

private theorem polyRule_ofLib (Q : CoupledDraws.Rule) (k : ℕ) :
    EuclideanBall.polynomialRule Q k ↔ polyRule (ofLibRule Q) k := Iff.rfl

private theorem optimalLine_iff (b a E : ℝ) :
    OptimalLine b a E ↔ Angle.OptimalLine b a E := by
  constructor
  · rintro ⟨hup, hlo⟩
    refine ⟨fun x hx => ?_, fun Q => ?_⟩
    · rw [totalRisk_ofLib]
      exact hup x ((inBall_iff x).mpr hx)
    · obtain ⟨x, hsp, hge⟩ := hlo (ofLibRule Q)
      exact ⟨x, (inBall_iff x).mp hsp.le, hsp, by rwa [totalRisk_ofLib]⟩
  · rintro ⟨hup, hlo⟩
    refine ⟨fun x hx => ?_, fun Q => ?_⟩
    · rw [totalRisk_eq_lib, toLib_linearRule]
      exact hup x ((inBall_iff x).mp hx)
    · obtain ⟨x, _, hsp, hge⟩ := hlo (toLibRule Q)
      exact ⟨x, hsp, by rwa [totalRisk_eq_lib]⟩

private theorem totalThreshold_of_lib {b a E : ℝ} {d : ℕ}
    (h : Angle.TotalThreshold b a E d) : TotalThreshold b a E d := by
  obtain ⟨hpoly, hup, hlo, huniq, Q, e, hQpoly, hcomm, hlt, hQup⟩ := h
  refine ⟨hpoly, fun x hx => ?_, fun Q' hQ' => ?_, fun Q' hQ' hne => ?_,
    ofLibRule Q, e, (polyRule_ofLib Q _).mp hQpoly, hcomm, hlt, fun x hx => ?_⟩
  · rw [totalRisk_eq_lib, toLib_linearRule]
    exact hup x ((inBall_iff x).mp hx)
  · obtain ⟨x, _, hsp, hge⟩ := hlo (toLibRule Q') ((polyRule_iff Q' d).mp hQ')
    exact ⟨x, hsp, by rwa [totalRisk_eq_lib]⟩
  · have hne' : toLibRule Q' ≠ Angle.line a := fun heq =>
      hne (by rw [← ofLib_toLib Q', heq]; rfl)
    obtain ⟨x, _, hsp, hgt⟩ := huniq (toLibRule Q') ((polyRule_iff Q' d).mp hQ') hne'
    exact ⟨x, hsp, by rwa [totalRisk_eq_lib]⟩
  · rw [← totalRisk_ofLib]
    exact hQup x ((inBall_iff x).mp hx)

private def toLibWeights (w : Bool → ℝ) : CoupledDraws.Weights :=
  fun i _ => w i

private def ofLibWeights (w : CoupledDraws.Weights) : Bool → ℝ :=
  fun i => w i ⟨site i, Finset.mem_singleton_self _⟩

private theorem weighting_eq (w : CoupledDraws.Weights) (x : Fin 3 → ℝ) :
    CoupledDraws.risk (weighting w) x = meanRisk (fun i t => ofLibWeights w i * t) x := by
  rw [meanRisk_ofLib]
  have h : ofLibRule (weighting w) = fun i t => ofLibWeights w i * t := by
    funext i t
    change ∑ j : ↥(panel i), w i j * t = w i ⟨site i, Finset.mem_singleton_self _⟩ * t
    rw [Finset.sum_eq_single ⟨site i, Finset.mem_singleton_self _⟩]
    · intro j _ hj
      exact False.elim (hj (Subtype.ext (Finset.mem_singleton.mp j.2)))
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
  rw [h]

private theorem moment_eq_lib (δ : ℝ) : moment δ = Angle.moment δ := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih =>
    change tan (turn δ j) * moment δ j = tan (Angle.turn δ j) * Angle.moment δ j
    rw [ih]
    rfl

end Bridge

/-! ## Principal theorem proofs -/

section Proofs

open PolynomialDegree.Statistics.Estimation
open PolynomialDegree.Statistics.Estimation.CoupledDraws
open PolynomialDegree.Statistics.Estimation.CoupledDraws.EuclideanBall
open PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

/-- Complete classification for all real hidden coefficients `b` (Theorem 1). -/
theorem total_classification :
    ∀ b : ℝ,
      (b = 0 → OptimalLine b 1 1) ∧
      (2 ≤ b ^ 2 → OptimalLine b 2 (2 * b ^ 2)) ∧
      (0 < b ^ 2 → b ^ 2 < 2 →
        let δ := arctan (b ^ 2 / 2)
        let a := 1 + b ^ 2 / 2
        (OptimalLine b a (a ^ 2) ↔ Exceptional δ) ∧
        (¬ Exceptional δ ↔ ∃ h m r, Band δ h m r) ∧
        ∀ h m r, Band δ h m r → TotalThreshold b a (a ^ 2) (2 * m * h + 2)) := by
  intro b
  obtain ⟨hz, ht, hint⟩ := Angle.total_classification b
  refine ⟨fun h0 => (optimalLine_iff b 1 1).mpr (hz h0),
    fun h2 => (optimalLine_iff b 2 (2 * b ^ 2)).mpr (ht h2), fun hp hlt => ?_⟩
  obtain ⟨hopt, hsplit, hband⟩ := hint hp hlt
  exact ⟨(optimalLine_iff _ _ _).trans hopt, hsplit,
    fun h m r hb => totalThreshold_of_lib (hband h m r hb)⟩

/-- Every odd degree from five onward occurs on a nonempty open interval of positive coefficients,
and no other finite first improving degree occurs (Corollary 2). -/
theorem every_odd_degree_open_interval :
    (∀ m : ℕ, 0 < m → ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ b₁ < b₂ ∧ b₂ ^ 2 < 2 ∧
      ∀ b ∈ Set.Ioo b₁ b₂, TotalThreshold b (1 + b ^ 2 / 2) ((1 + b ^ 2 / 2) ^ 2) (2 * m + 2)) ∧
    (∀ (h m : ℕ) (r : ℝ) (δ : ℝ), Band δ h m r → Odd (2 * m * h + 3) ∧ 5 ≤ 2 * m * h + 3) := by
  constructor
  · intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
    let r₁ : ℝ := (3 * (m : ℝ) + 1) / (3 * (m : ℝ) ^ 2)
    let r₂ : ℝ := (4 * (m : ℝ) + 1) / (4 * (m : ℝ) ^ 2)
    have hr₂_pos : 0 < r₂ := by unfold r₂; positivity
    have hr₂_lt_r₁ : r₂ < r₁ := by
      unfold r₁ r₂
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hr₁_lt_two : r₁ < 2 := by
      unfold r₁
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hr₂_gt : 1 < (m : ℝ) * r₂ := by
      unfold r₂
      rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
      nlinarith
    have hr₁_lt : ((m : ℝ) - 1) * r₁ < 1 := by
      unfold r₁
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    let δ₁ : ℝ := π / (4 * (1 + r₁))
    let δ₂ : ℝ := π / (4 * (1 + r₂))
    have hδ₁_pos : 0 < δ₁ := by unfold δ₁; positivity
    have hδ₁_lt_δ₂ : δ₁ < δ₂ := by
      unfold δ₁ δ₂
      exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
    have hδ₂_lt : δ₂ < π / 4 := by
      unfold δ₂
      exact div_lt_div_of_pos_left pi_pos (by positivity) (by linarith)
    have htan_pos : 0 < tan δ₁ := tan_pos_of_pos_of_lt_pi_div_two hδ₁_pos
      (by linarith [pi_pos])
    have htan_lt : tan δ₁ < tan δ₂ := strictMonoOn_tan
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hδ₁_lt_δ₂
    have htan_lt_one : tan δ₂ < 1 := by
      rw [← tan_pi_div_four]
      exact strictMonoOn_tan
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hδ₂_lt
    let b₁ : ℝ := √(2 * tan δ₁)
    let b₂ : ℝ := √(2 * tan δ₂)
    have hb₁_pos : 0 < b₁ := Real.sqrt_pos.mpr (by linarith)
    have hb₁_sq : b₁ ^ 2 = 2 * tan δ₁ := Real.sq_sqrt (by linarith)
    have hb₂_sq : b₂ ^ 2 = 2 * tan δ₂ := Real.sq_sqrt (by linarith)
    have hb₁_lt_b₂ : b₁ < b₂ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    refine ⟨b₁, b₂, hb₁_pos, hb₁_lt_b₂, by linarith, fun b hb => ?_⟩
    have hb_pos : 0 < b := hb₁_pos.trans hb.1
    have hb_sq_gt : b₁ ^ 2 < b ^ 2 := by nlinarith [hb.1]
    have hb_sq_lt : b ^ 2 < b₂ ^ 2 := by nlinarith [hb.2]
    have hbp : 0 < b ^ 2 := by positivity
    have hblt : b ^ 2 < 2 := by linarith
    let δ : ℝ := arctan (b ^ 2 / 2)
    have hδ_gt : δ₁ < δ := by
      unfold δ
      have h1 : arctan (tan δ₁) = δ₁ := arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [← h1]
      exact arctan_lt_arctan_iff.mpr (by linarith)
    have hδ_lt : δ < δ₂ := by
      unfold δ
      have h2 : arctan (tan δ₂) = δ₂ := arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])
      rw [← h2]
      exact arctan_lt_arctan_iff.mpr (by linarith)
    let r : ℝ := π / (4 * δ) - 1
    have hT_gt : 1 + r₂ < π / (4 * δ) := by
      have h1 : π / (4 * δ₂) = 1 + r₂ := by
        unfold δ₂
        have hpi := pi_pos
        field_simp
      rw [← h1]
      exact div_lt_div_of_pos_left pi_pos (by linarith) (by linarith)
    have hT_lt : π / (4 * δ) < 1 + r₁ := by
      have h1 : π / (4 * δ₁) = 1 + r₁ := by
        unfold δ₁
        have hpi := pi_pos
        field_simp
      rw [← h1]
      exact div_lt_div_of_pos_left pi_pos (by linarith) (by linarith)
    have hr_gt : r₂ < r := by unfold r; linarith
    have hr_lt : r < r₁ := by unfold r; linarith
    have hband : Band δ 1 m r := by
      refine ⟨odd_one, ⟨hr₂_pos.trans hr_gt, hr_lt.trans hr₁_lt_two⟩, ?_, hm, ?_, ?_⟩
      · unfold r; push_cast; ring
      · have hm0 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
        exact (mul_le_mul_of_nonneg_left hr_lt.le hm0).trans_lt hr₁_lt
      · exact hr₂_gt.trans (mul_lt_mul_of_pos_left hr_gt hmpos)
    have hth := (total_classification b).2.2 hbp hblt |>.2.2 1 m r hband
    simpa only [mul_one] using hth
  · intro h m r δ hb
    obtain ⟨⟨k, rfl⟩, _, _, hm, _, _⟩ := hb
    refine ⟨⟨m * (2 * k + 1) + 1, by ring⟩, ?_⟩
    have hmul : 1 ≤ m * (2 * k + 1) := Nat.mul_pos hm (by omega)
    have hmul2 : 2 * m * (2 * k + 1) = 2 * (m * (2 * k + 1)) := by ring
    omega

/-- Quantitative bound on the unrestricted risk gain (Theorem 3). -/
theorem gain_bound :
    ∀ (b : ℝ), 0 < b ^ 2 → b ^ 2 < 2 → ∀ (h m : ℕ) (r : ℝ),
      Band (arctan (b ^ 2 / 2)) h m r → ∀ Q : Rule,
        ∃ x, onSphere x ∧
          (1 + b ^ 2 / 2) ^ 2 - totalRisk b Q x ≤ 4 * π / ((m : ℝ) ^ 4 * (h : ℝ) ^ 3) ∧
          (1 + b ^ 2 / 2) ^ 2 - totalRisk b Q x ≤ 32 * π / ((2 * (m : ℝ) * h + 3) - 3) ^ 3 := by
  intro b hp hlt h m r hb Q
  obtain ⟨x, _, hsp, h1, h2⟩ := Angle.gain_bound b hp hlt h m r hb (toLibRule Q)
  rw [← totalRisk_eq_lib] at h1 h2
  exact ⟨x, hsp, h1, h2⟩

/-- Finite real cosine quadrature (Lemma 8). -/
theorem finite_cosine_quadrature :
    (∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosSemidef →
      ∃ w θ : Fin (n + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, θ i ∈ Set.Icc 0 (π / 2)) ∧
        ∀ k ≤ n, (∑ i, w i * cos (2 * (k : ℝ) * θ i)) = c k) ∧
    (∀ (c : ℕ → ℝ) (n : ℕ), (toeplitz c n).PosDef → ∀ t : ℝ,
      ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
        (∀ f : ℝ → ℝ, (∀ x, f x ≤ 0) → f t < 0 → L f < 0) ∧
        ∀ k ≤ n, L (fun x => cos (2 * (k : ℝ) * x)) = c k) :=
  ⟨Angle.toeplitz_atoms, Angle.toeplitz_quadrature_at⟩

/-- Cleared-denominator Toeplitz moment determinant identity (Lemma 9). -/
theorem moment_determinant {δ : ℝ} {n : ℕ} (hc : ∀ j < n, cos (turn δ j) ≠ 0) :
    (∏ i ∈ range (n + 1), denomFactor δ i) ^ 2 * (toeplitz (moment δ) n).det =
      triangle (pivot δ) n := by
  rw [moment_eq_lib]
  exact Angle.moment_determinant hc

/-- Independent degree-seven certificate for the ordinary mean on the ball (Theorem 12,
Appendix A). -/
theorem ordinary_mean_degree_seven :
    ((∃ w : Bool → ℝ, ∀ x, inBall x → meanRisk (fun i t => w i * t) x ≤ 1 / 4) ∧
     (∀ w : Bool → ℝ, ∃ x, inBall x ∧ 1 / 4 ≤ meanRisk (fun i t => w i * t) x)) ∧
    (∀ Q : Rule, polyRule Q 6 → ∃ x, onSphere x ∧ 1 / 4 ≤ meanRisk Q x) ∧
    (∃ (Q : Rule) (E : ℝ), polyRule Q 7 ∧ (∀ t, Q false t = Q true t) ∧ E < 1 / 4 ∧
      ∀ x, inBall x → meanRisk Q x ≤ E) := by
  obtain ⟨_, _, ⟨⟨w, hwup⟩, hwlo⟩, hsix, ⟨Q, E, hQ7, hcomm, hlt, hQup⟩⟩ :=
    EuclideanBall.degreeSeparation
  refine ⟨⟨⟨ofLibWeights w, fun x hx => ?_⟩, fun w' => ?_⟩, fun Q' hQ' => ?_,
    ofLibRule Q, E, (polyRule_ofLib Q 7).mp hQ7, hcomm, hlt, fun x hx => ?_⟩
  · rw [← weighting_eq]
    exact hwup x ((inBall_iff x).mp hx)
  · obtain ⟨x, hx, hge⟩ := hwlo (toLibWeights w')
    rw [weighting_eq] at hge
    exact ⟨x, (inBall_iff x).mpr hx, hge⟩
  · obtain ⟨x, _, hsp, hge⟩ := hsix (toLibRule Q') ((polyRule_iff Q' 6).mp hQ')
    exact ⟨x, hsp, by rwa [meanRisk_eq_lib]⟩
  · rw [← meanRisk_ofLib]
    exact hQup x ((inBall_iff x).mp hx)

/-- Resonant finite-grid threshold and uniqueness (Appendix B, Lemma 13 and Proposition 14). -/
theorem resonant_grid_threshold_and_uniqueness :
    ∀ K : ℕ, 0 < K →
      let δ := π / (2 * (4 * (K : ℝ) + 1))
      let b := √(2 * tan δ)
      0 < b ∧ TotalThreshold b (1 + tan δ) ((1 + tan δ) ^ 2) (4 * K) := by
  intro K hK
  obtain ⟨hpos, ⟨hup, hlo⟩, ⟨Q, e, hQpoly, hcomm, hlt, hQup⟩⟩ := Angle.exact_threshold K hK
  have huniq := Angle.minimizer_unique K hK
  have he : Angle.hidden (Angle.angle K) = |Angle.hidden (Angle.angle K)| :=
    (abs_of_pos hpos).symm
  have hloss (R : CoupledDraws.Rule) (x : Fin 3 → ℝ) :
      Angle.loss (Angle.angle K) R x = Angle.totalRisk (Angle.hidden (Angle.angle K)) R x := by
    rw [Angle.angle_to_total he]
    congr 1
    funext i
    fin_cases i <;> simp [Angle.orient, hpos.le]
  have href : Angle.reference (Angle.angle K) = Angle.line (1 + tan (Angle.angle K)) := rfl
  have hpoly_ref : EuclideanBall.polynomialRule (Angle.line (1 + tan (Angle.angle K))) (4 * K) := by
    intro i
    refine ⟨Pi.single ⟨1, by omega⟩ (1 + tan (Angle.angle K)), fun t => ?_⟩
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [EuclideanBall.answer, Angle.line]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  change 0 < Angle.hidden (Angle.angle K) ∧
    TotalThreshold (Angle.hidden (Angle.angle K)) (1 + tan (Angle.angle K))
      ((1 + tan (Angle.angle K)) ^ 2) (4 * K)
  refine ⟨hpos, totalThreshold_of_lib ⟨hpoly_ref, ?_, ?_, ?_, Q, e, hQpoly, hcomm, hlt, ?_⟩⟩
  · intro x hx
    rw [← href, ← hloss]
    exact hup x hx
  · intro R hR
    obtain ⟨x, hx, hsp, hge⟩ := hlo R hR
    exact ⟨x, hx, hsp, by rwa [← hloss]⟩
  · intro R hR hne
    by_contra! hle
    apply hne
    rw [← href]
    exact huniq R hR fun x hx hsp => by rw [hloss]; exact hle x hx hsp
  · intro x hx
    rw [← hloss]
    exact hQup x hx

end Proofs

end PolynomialDegree.Main

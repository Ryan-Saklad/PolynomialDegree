module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleExceptionStatement
public import PolynomialDegree.Statistics.Estimation.WeightingAngleLow

@[expose] public section

/-! # Exact linear optimality at exceptional angles

For a strictly improving rule, the first variation of the symmetrized
odd correction must be strictly negative everywhere on the active circle.
Consecutive points separated by twice the phase share a signed observation.
This transports the strict inequality along a finite chain. Two vanishing
endpoint coefficients or a reflected cycle force a contradiction.

The sampled weighting question follows the semilinear comparison of
Chen, Valiant and Valiant, arXiv:1911.03605, Fact 1 and the discussion
following it. For the semilinear problem under a Euclidean bound see also
Brown-Cohen, arXiv:2112.13832, Theorem 2.4. The finite path and cycle
arguments below concern the unrestricted comparison for the three-site
family.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ : ℝ} {j : ℕ}

private def track (δ u : ℝ) (k : ℕ) := u + 2 * (k : ℝ) * phase δ

private def valueAt (δ u : ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  f (first δ (π / 4 + track δ u k))

private def flux (δ u : ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  sin (track δ u k) * valueAt δ u f k

private theorem match_next (h : δ ∈ Set.Ioo 0 (π / 4)) (u : ℝ) (k : ℕ) :
    second δ (π / 4 + track δ u k) = -first δ (π / 4 + track δ u (k+1)) := by
  apply mul_right_cancel₀ (phase_cos h).ne'
  rw [second_cos h, neg_mul, first_cos h]
  unfold track
  push_cast
  ring_nf

/-- The lower witness can always be taken on the reference maximizing circle. -/
def CircleOptimal (δ : ℝ) : Prop :=
  ∀ Q : Rule, ∃ θ, (1 + tan δ)^2 ≤ loss δ Q (population δ θ)

theorem CircleOptimal.linear (c : CircleOptimal δ) (h : δ ∈ Set.Ioo 0 (π / 4)) :
    LinearOptimal δ := by
  refine ⟨reference_upper h, fun Q => ?_⟩
  obtain ⟨θ, bound⟩ := c Q
  exact ⟨_, (sphere h θ).1, (sphere h θ).2, bound⟩

private theorem transport (h : δ ∈ Set.Ioo 0 (π / 4)) (u : ℝ)
    (test : ∀ f : ℝ → ℝ, (∀ x, f (-x) = -f x) →
      (∀ k, cos (track δ u k) * valueAt δ u f (k+1) < flux δ u f k) → False) :
    CircleOptimal δ := by
  intro Q
  by_contra! fail
  have strict (θ : ℝ) : directionAt δ Q θ < 0 :=
    negative_on_circle h Q θ (fail θ)
  let f := oddMap (correction δ Q false + correction δ Q true)
  have odd (x : ℝ) : f (-x) = -f x := by simp [f, odd_apply, add_comm]
  have neg (θ : ℝ) : variationMap δ f θ < 0 := by
    dsimp only [f]
    rw [symmetrize]
    linarith only [strict θ, strict (π - θ), strict (θ + π), strict (-θ)]
  apply test f odd
  intro k
  have lt := neg (π / 4 + track δ u k)
  rw [variation_apply, match_next h, odd, cos_add, sin_add, cos_pi_div_four,
    sin_pi_div_four] at lt
  unfold flux valueAt
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ √2 by positivity)
  linarith only [lt]

private theorem transfer {a b x y : ℝ} (pos : 0 < a * b)
    (lt : a * x < a * y) : b * x < b * y := by
  have aux := mul_lt_mul_of_pos_left lt pos
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  linarith only [aux]

/-- The path begins with zero sine and ends with zero cosine. Each
intervening pair of coefficients has common sign. -/
theorem circle_optimal_closed (h : δ ∈ Set.Ioo 0 (π / 4)) (_hj : 0 < j)
    (hp : ∀ k : ℕ, k < j →
      0 < sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ))
    (h0 : cos (2 * (j : ℝ) * phase δ) = 0) : CircleOptimal δ := by
  apply transport h 0
  intro f _ strict
  have nonpos (k : ℕ) (hk : k ≤ j) : flux δ 0 f k ≤ 0 := by
    induction k with
    | zero => simp [flux, track]
    | succ k ih =>
      have pos : 0 < cos (track δ 0 k) * sin (track δ 0 (k+1)) := by
        simpa [track, mul_comm] using hp k hk
      have lt := (strict k).trans_le (ih (by omega))
      have aux := transfer (x := valueAt δ 0 f (k+1)) (y := 0) pos (by simpa using lt)
      simpa [flux] using aux.le
  have lt := (strict j).trans_le (nonpos j le_rfl)
  simp [track, h0] at lt

theorem linear_optimal_closed (h : δ ∈ Set.Ioo 0 (π / 4)) (_hj : 0 < j)
    (hp : ∀ k : ℕ, k < j →
      0 < sin (2 * ((k : ℝ) + 1) * phase δ) * cos (2 * (k : ℝ) * phase δ))
    (h0 : cos (2 * (j : ℝ) * phase δ) = 0) : LinearOptimal δ :=
  (circle_optimal_closed h _hj hp h0).linear h

private theorem cycle_sign (hj : 0 < j) (hd : 0 < δ) (hdπ : 4 * (j : ℝ) * δ = π)
    (m : ℕ) : 0 < sin ((4 * (m : ℝ) + 3) * δ) * sin ((4 * (m : ℝ) + 1) * δ) := by
  let r := m % j
  let q := m / j
  have small : (r : ℝ) + 1 ≤ (j : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt m hj)
  have key : (m : ℝ) = (r : ℝ) + (j : ℝ) * q := by
    exact_mod_cast (Nat.mod_add_div m j).symm
  have eq (a : ℝ) :
      (4 * (m : ℝ) + a) * δ = (4 * (r : ℝ) + a) * δ + (q : ℝ) * π := by
    rw [key, ← hdπ]
    ring
  have top : (4 * (r : ℝ) + 3) * δ < π := by
    rw [← hdπ]
    exact mul_lt_mul_of_pos_right (by linarith) hd
  have pos₃ : 0 < sin ((4 * (r : ℝ) + 3) * δ) :=
    sin_pos_of_pos_of_lt_pi (by positivity) top
  have pos₁ : 0 < sin ((4 * (r : ℝ) + 1) * δ) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  rw [eq 3, eq 1, sin_add_nat_mul_pi, sin_add_nat_mul_pi,
    mul_mul_mul_comm, ← sq, ← pow_mul, mul_comm q 2, pow_mul]
  simpa using mul_pos pos₃ pos₁

private theorem cycle_pair (hj : 0 < j) (hd : 0 < δ) (hdπ : 4 * (j : ℝ) * δ = π)
    (n : ℕ) (hn : phase δ = 2 * (n : ℝ) * δ) (k : ℕ) :
    0 < cos (track δ δ k) * sin (track δ δ (k+1)) := by
  have a : track δ δ k + π / 2 = (4 * (((k+1)*n : ℕ) : ℝ) + 3) * δ := by
    have e : π / 4 - δ = 2 * (n : ℝ) * δ := hn
    unfold track
    rw [hn]
    push_cast
    linear_combination 2 * e
  have b : track δ δ (k+1) = (4 * (((k+1)*n : ℕ) : ℝ) + 1) * δ := by
    unfold track
    rw [hn]
    push_cast
    ring
  rw [← sin_add_pi_div_two, a, b]
  exact cycle_sign hj hd hdπ _

private theorem reverse_link {a b n : ℕ} (period : 2 * (j : ℝ) * phase δ = (n : ℝ) * π)
    (ab : a + b = j) :
    sin (track δ δ (b+1)) = (-1 : ℝ) ^ n * cos (track δ δ a) := by
  have eq : track δ δ (b+1) = π / 2 - track δ δ a + (n : ℝ) * π := by
    unfold track
    rw [← period, ← ab]
    unfold phase
    push_cast
    ring
  rw [eq, sin_add_nat_mul_pi, sin_pi_div_two_sub]

private theorem flux_period {n : ℕ} (period : 2 * (j : ℝ) * phase δ = (n : ℝ) * π)
    (f : ℝ → ℝ) (odd : ∀ x, f (-x) = -f x) :
    flux δ δ f j = flux δ δ f 0 := by
  have sign (m : ℕ) (x : ℝ) : f ((-1) ^ m * x) = (-1) ^ m * f x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_neg_one, neg_mul, odd, ih, neg_mul]
  have shift : track δ δ j = track δ δ 0 + (n : ℝ) * π := by
    simpa [track] using congrArg (δ + ·) period
  have obs : first δ (π / 4 + track δ δ j) =
      (-1 : ℝ) ^ n * first δ (π / 4 + track δ δ 0) := by
    rw [shift, ← add_assoc]
    unfold first
    rw [sin_add_nat_mul_pi, cos_add_nat_mul_pi]
    ring
  unfold flux valueAt
  rw [obs, sign, shift, sin_add_nat_mul_pi, mul_mul_mul_comm, ← sq,
    ← pow_mul, mul_comm n 2, pow_mul]
  simp

/-- At a reciprocal odd quarter-angle the path returns to its initial
position modulo a half-turn, with reflected links of reciprocal ratio. -/
theorem circle_optimal_cycle (h : δ ∈ Set.Ioo 0 (π / 4)) (hj : Odd j)
    (hd : δ = π / (4 * (j : ℝ))) : CircleOptimal δ := by
  obtain ⟨n, en⟩ := hj
  have pos : 0 < j := by omega
  have hdπ : 4 * (j : ℝ) * δ = π := by
    rw [hd]
    field_simp
  have eq : (j : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast en
  have hn : phase δ = 2 * (n : ℝ) * δ := by
    unfold phase
    rw [eq] at hdπ
    linarith
  have period : 2 * (j : ℝ) * phase δ = (n : ℝ) * π := by
    rw [hn, ← hdπ]
    ring
  apply transport h δ
  intro f odd strict
  have base : flux δ δ f 1 < flux δ δ f j := by
    rw [flux_period period f odd]
    have eq₁ : sin (track δ δ 1) = cos (track δ δ 0) := by
      rw [show track δ δ 1 = π / 2 - track δ δ 0 by
        unfold track phase
        push_cast
        ring, sin_pi_div_two_sub]
    unfold flux
    rw [eq₁]
    exact strict 0
  have chain (a b : ℕ) (sum : a + b = j + 1) (ha : 1 ≤ a) :
      flux δ δ f a < flux δ δ f b := by
    induction a generalizing b with
    | zero => omega
    | succ a ih =>
      by_cases az : a = 0
      · subst a
        obtain rfl : b = j := by omega
        exact base
      have ab : a + b = j := by omega
      have prev := ih (b+1) (by omega) (by omega)
      have link := (strict a).trans prev
      unfold flux at link
      rw [reverse_link period ab, mul_comm ((-1 : ℝ) ^ n), mul_assoc] at link
      have move := transfer (cycle_pair pos h.1 hdπ n hn a) link
      have mirror : sin (track δ δ (a+1)) * ((-1 : ℝ) ^ n * valueAt δ δ f (b+1)) =
          cos (track δ δ b) * valueAt δ δ f (b+1) := by
        rw [reverse_link period ((Nat.add_comm b a).trans ab), mul_mul_mul_comm,
          ← sq, ← pow_mul, mul_comm n 2, pow_mul]
        simp
      rw [mirror] at move
      exact move.trans (strict b)
  exact lt_asymm base (chain j 1 rfl pos)

theorem linear_optimal_cycle (h : δ ∈ Set.Ioo 0 (π / 4)) (hj : Odd j)
    (hd : δ = π / (4 * (j : ℝ))) : LinearOptimal δ :=
  (circle_optimal_cycle h hj hd).linear h


end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

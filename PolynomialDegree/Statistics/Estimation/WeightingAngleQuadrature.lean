module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic

@[expose] public section

/-! # Positive quadrature with prescribed even cosine moments

A strictly convex decreasing positive sequence gives strictly positive weights
after its constant tail is represented by an atom at π/4. The remaining
weights use the finite Fejér kernel expansion for convex coefficients, as in
L. Grafakos, *Classical Fourier Analysis*, 3rd ed. (2014), Lemma 3.3.3,
equation (3.3.3) and the proof of Theorem 3.3.4. Orthogonality on a grid of
4N + 1 points then allows continuous changes in the first 2N moments.

The rule is a finite linear combination of evaluations on arbitrary functions.
No regularity of a function integrated by the rule is required.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Filter Topology Finset Real

private def dirichlet (n : ℕ) (y : ℝ) :=
  1 + 2 * ∑ k ∈ range n, cos (((k + 1 : ℕ) : ℝ) * y)

private def fejer (n : ℕ) (y : ℝ) :=
  (∑ k ∈ range (n + 1), cos (k * y)) ^ 2 + (∑ k ∈ range (n + 1), sin (k * y)) ^ 2

private lemma fejer_nonneg (n : ℕ) (y : ℝ) : 0 ≤ fejer n y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma fejer_succ (n : ℕ) (y : ℝ) :
    fejer (n + 1) y = fejer n y + dirichlet (n + 1) y := by
  let C := ∑ k ∈ range (n + 1), cos (k * y)
  let S := ∑ k ∈ range (n + 1), sin (k * y)
  have hC : (∑ k ∈ range (n + 1), cos (((k + 1 : ℕ) : ℝ) * y)) =
      C * cos y - S * sin y := by
    unfold C S
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, cos_add]
  have hS : (∑ k ∈ range (n + 1), sin (((k + 1 : ℕ) : ℝ) * y)) =
      S * cos y + C * sin y := by
    unfold C S
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add]
  change (∑ k ∈ range (n + 1 + 1), cos (k * y)) ^ 2 +
      (∑ k ∈ range (n + 1 + 1), sin (k * y)) ^ 2 =
    C ^ 2 + S ^ 2 + dirichlet (n + 1) y
  rw [sum_range_succ', sum_range_succ' (fun k => sin (k * y)), dirichlet, hC, hS, Nat.cast_zero,
    zero_mul, sin_zero, cos_zero]
  linear_combination (C ^ 2 + S ^ 2) * (sin_sq_add_cos_sq y)

private def spectral (h : ℕ → ℝ) (n : ℕ) (y : ℝ) :=
  h 0 - h (n + 1) +
    2 * ∑ k ∈ range n, (h (k + 1) - h (n + 1)) * cos (((k + 1 : ℕ) : ℝ) * y)

private lemma spectral_succ (h : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    spectral h (n + 1) y =
      spectral h n y + (h (n + 1) - h (n + 2)) * dirichlet (n + 1) y := by
  have e :
      (∑ k ∈ range (n + 1), (h (k + 1) - h (n + 2)) * cos (((k + 1 : ℕ) : ℝ) * y)) =
      (∑ k ∈ range n, (h (k + 1) - h (n + 1)) * cos (((k + 1 : ℕ) : ℝ) * y)) +
        (h (n + 1) - h (n + 2)) * ∑ k ∈ range (n + 1), cos (((k + 1 : ℕ) : ℝ) * y) := by
    rw [sum_range_succ, mul_sum, sum_range_succ (fun k =>
      (h (n + 1) - h (n + 2)) * cos (((k + 1 : ℕ) : ℝ) * y)), ← add_assoc]
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  unfold spectral dirichlet
  rw [e]
  ring

/-- Strict convexity leaves a positive multiple of the zeroth Fejér kernel. -/
private lemma spectral_pos (h : ℕ → ℝ) (hd : ∀ k, h (k + 1) < h k)
    (hc : ∀ k, h (k + 1) - h (k + 2) < h k - h (k + 1)) (n : ℕ) (y : ℝ) :
    0 < spectral h n y := by
  have gap : (h (n + 1) - h (n + 2)) * fejer n y < spectral h n y := by
    induction n with
    | zero => simpa [fejer, spectral] using hc 0
    | succ n ih =>
      rw [spectral_succ, fejer_succ]
      refine lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (hc (n + 1)).le
          (show 0 ≤ fejer n y + dirichlet (n + 1) y from
            (fejer_succ n y) ▸ fejer_nonneg (n + 1) y)) ?_
      rw [mul_add]
      exact add_lt_add_left ih _
  exact lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr (hd (n + 1)).le)
    (fejer_nonneg n y)) gap

private def node (n i : ℕ) : ℝ := π / 4 + π / n * i

private def wave (j : ℕ) (x : ℝ) : ℝ := cos (2 * (j : ℝ) * x)

private lemma wave_sum {j n : ℕ} (hj : 0 < j) (hjn : j < n) :
    ∑ i ∈ range n, wave j (node n i) = 0 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast hj.trans hjn
  let a := 2 * (j : ℝ) * π / n
  have ha : 0 < sin (a / 2) := by
    have hjn' : (j : ℝ) < n := by exact_mod_cast hjn
    rw [show a / 2 = (j : ℝ) * π / n by unfold a; ring]
    refine sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ hn).mpr ?_)
    simpa [mul_comm] using mul_lt_mul_of_pos_left hjn' pi_pos
  have h : (∑ i ∈ range n, wave j (node n i)) =
      ∑ i ∈ range n, cos (a * i + 2 * (j : ℝ) * (π / 4)) := by
    refine sum_congr rfl fun i _ => ?_
    unfold wave node a
    congr 1
    ring
  apply mul_left_cancel₀ ha.ne'
  rw [h, sin_mul_sum_cos, show n * a / 2 = (j : ℝ) * π by
    unfold a
    field_simp, sin_nat_mul_pi, zero_mul, mul_zero]

private lemma wave_product_le {j k n : ℕ} (hj : 0 < j) (h : j ≤ k) (hn : j + k < n) :
    (∑ i ∈ range n, wave j (node n i) * wave k (node n i)) =
      if j = k then (n : ℝ) / 2 else 0 := by
  have pair :
      2 * (∑ i ∈ range n, wave j (node n i) * wave k (node n i)) =
        (∑ i ∈ range n, wave (j + k) (node n i)) +
        ∑ i ∈ range n, wave (k - j) (node n i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold wave
    rw [Nat.cast_add, Nat.cast_sub h, mul_add, mul_sub, add_mul, sub_mul, cos_add, cos_sub]
    ring
  rw [wave_sum (by omega) hn, zero_add] at pair
  split_ifs with eq
  · subst k
    rw [Nat.sub_self, show (∑ i ∈ range n, wave 0 (node n i)) = n by simp [wave]] at pair
    linarith
  · rw [wave_sum (by omega) (by omega)] at pair
    linarith

private lemma wave_product {j k n : ℕ} (hj : 0 < j) (hk : 0 < k) (hn : j + k < n) :
    (∑ i ∈ range n, wave j (node n i) * wave k (node n i)) =
      if j = k then (n : ℝ) / 2 else 0 := by
  rcases le_total j k with h | h
  · exact wave_product_le hj h hn
  · simp_rw [mul_comm (wave j _), wave_product_le hk h (show k + j < n by omega),
      eq_comm (a := k)]

private lemma odd_quarter (j : ℕ) : wave (2 * j + 1) (π / 4) = 0 := by
  unfold wave
  rw [show 2 * ((2 * j + 1 : ℕ) : ℝ) * (π / 4) = j * π + π / 2 by push_cast; ring,
    cos_add_pi_div_two, sin_nat_mul_pi, neg_zero]

private lemma even_quarter (j : ℕ) : wave (2 * j + 2) (π / 4) = (-1 : ℝ) ^ (j + 1) := by
  unfold wave
  rw [show 2 * ((2 * j + 2 : ℕ) : ℝ) * (π / 4) = ((j + 1 : ℕ) : ℝ) * π by
    push_cast
    ring, cos_nat_mul_pi]

private def weight (N : ℕ) (c : ℝ) (u w : ℕ → ℝ) (x : ℝ) : ℝ :=
  1 - c + 2 * ∑ k ∈ range N, (u k * wave (2 * k + 1) x + w k * wave (2 * k + 2) x)

private lemma weight_sum (N n : ℕ) (c : ℝ) (u w : ℕ → ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ range n, weight N c u w (node n i) * f (node n i)) =
    (1 - c) * (∑ i ∈ range n, f (node n i)) + 2 * ∑ k ∈ range N,
      (u k * (∑ i ∈ range n, wave (2 * k + 1) (node n i) * f (node n i)) +
       w k * (∑ i ∈ range n, wave (2 * k + 2) (node n i) * f (node n i))) := by
  let g (i k : ℕ) := u k * (wave (2 * k + 1) (node n i) * f (node n i)) +
    w k * (wave (2 * k + 2) (node n i) * f (node n i))
  have e (i : ℕ) : weight N c u w (node n i) * f (node n i) =
      (1 - c) * f (node n i) + 2 * ∑ k ∈ range N, g i k := by
    simp only [weight, g, add_mul, mul_assoc, sum_mul]
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  unfold g
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]

private lemma weight_mass (N : ℕ) (c : ℝ) (u w : ℕ → ℝ) {n : ℕ} (hn : 4 * N < n) :
    ∑ i ∈ range n, weight N c u w (node n i) * 1 = (1 - c) * n := by
  rw [weight_sum N n c u w (fun _ => 1)]
  simp only [mul_one, sum_const, card_range, nsmul_eq_mul]
  suffices (∑ k ∈ range N,
      (u k * (∑ i ∈ range n, wave (2 * k + 1) (node n i)) +
       w k * (∑ i ∈ range n, wave (2 * k + 2) (node n i)))) = 0 by
    rw [this, mul_zero, add_zero]
  refine sum_eq_zero fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [wave_sum (by omega) (by omega), wave_sum (by omega) (by omega), mul_zero, mul_zero,
    zero_add]

private lemma weight_wave (N : ℕ) (c : ℝ) (u w : ℕ → ℝ) {n : ℕ} (hn : 4 * N < n)
    {j : ℕ} (hj : 0 < j) (hjn : j ≤ 2 * N) :
    (∑ i ∈ range n, weight N c u w (node n i) * wave j (node n i)) =
      ∑ k ∈ range N, ((if 2 * k + 1 = j then u k * n else 0) +
        (if 2 * k + 2 = j then w k * n else 0)) := by
  rw [weight_sum, wave_sum hj (by omega), mul_zero, zero_add, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [wave_product (by omega) hj (by omega), wave_product (by omega) hj (by omega)]
  split_ifs <;> ring

private lemma weight_odd (N : ℕ) (c : ℝ) (u w : ℕ → ℝ) {n : ℕ} (hn : 4 * N < n)
    {j : ℕ} (hj : j < N) :
    (∑ i ∈ range n, weight N c u w (node n i) * wave (2 * j + 1) (node n i)) = u j * n := by
  rw [weight_wave N c u w hn (by omega) (by omega), sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro k _ ne
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

private lemma weight_even (N : ℕ) (c : ℝ) (u w : ℕ → ℝ) {n : ℕ} (hn : 4 * N < n)
    {j : ℕ} (hj : j < N) :
    (∑ i ∈ range n, weight N c u w (node n i) * wave (2 * j + 2) (node n i)) = w j * n := by
  rw [weight_wave N c u w hn (by omega) (by omega), sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro k _ ne
    rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add]

private def integrateGrid (n : ℕ) (c : ℝ) (w : ℝ → ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := c * f (π / 4) + (∑ i ∈ range n, w (node n i) * f (node n i)) / n
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    have e : (∑ i ∈ range n, w (node n i) * (a * f (node n i))) =
        a * ∑ i ∈ range n, w (node n i) * f (node n i) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    ring

private lemma integrateGrid_neg {n : ℕ} {c : ℝ} {w : ℝ → ℝ} (hn : 0 < n)
    (hc : 0 ≤ c) (hw : ∀ i ∈ range n, 0 ≤ w (node n i)) (hp : 0 < w (node n 0))
    (f : ℝ → ℝ) (hf : ∀ x, f x < 0) : integrateGrid n c w f < 0 := by
  show c * f (π / 4) + (∑ i ∈ range n, w (node n i) * f (node n i)) / n < 0
  apply add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos hc (hf _).le)
  refine div_neg_of_neg_of_pos (Finset.sum_neg' ?_ ?_) (by positivity)
  · exact fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hf _).le
  · exact ⟨0, mem_range.mpr hn, mul_neg_of_pos_of_neg hp (hf _)⟩

private lemma wave_shift (x : ℝ) (k : ℕ) :
    cos (((k + 1 : ℕ) : ℝ) * (4 * x + π)) = (-1 : ℝ) ^ (k + 1) * wave (2 * k + 2) x := by
  unfold wave
  rw [mul_add, cos_add_nat_mul_pi]
  congr 2
  push_cast
  ring

private lemma weight_zero (N : ℕ) (h : ℕ → ℝ) (h0 : h 0 = 1) (u v : ℕ → ℝ)
    (u0 : ∀ k, u k = 0) (v0 : ∀ k, v k = (-1 : ℝ) ^ (k + 1) * h (k + 1))
    (x : ℝ) :
    weight N (h (N + 1)) u (fun k => v k - h (N + 1) * (-1) ^ (k + 1)) x =
      spectral h N (4 * x + π) := by
  unfold weight spectral
  rw [h0]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  simp only [u0, v0, wave_shift]
  ring

private lemma continuous_weight (N : ℕ) (c : ℝ) (u v : ℝ → ℕ → ℝ)
    (cu : ∀ k, ContinuousAt (fun t => u t k) 0)
    (cv : ∀ k, ContinuousAt (fun t => v t k) 0) (x : ℝ) :
    ContinuousAt (fun t => weight N c (u t) (fun k => v t k - c * (-1) ^ (k + 1)) x) 0 := by
  unfold ContinuousAt weight
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ ?_))
  intro k _
  exact ((cu k).tendsto.mul tendsto_const_nhds).add
    (((cv k).tendsto.sub tendsto_const_nhds).mul tendsto_const_nhds)

private lemma rule_of_weights (N : ℕ) (u v : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    {n : ℕ} (hn : 4 * N < n)
    (hw : ∀ i ∈ range n, 0 ≤ weight N c u (fun k => v k - c * (-1) ^ (k + 1)) (node n i))
    (hp : 0 < weight N c u (fun k => v k - c * (-1) ^ (k + 1)) (node n 0)) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      L = integrateGrid n c (weight N c u (fun k => v k - c * (-1) ^ (k + 1))) ∧
      (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧ L (fun _ => 1) = 1 ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = u k) ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) = v k) := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  let w (k : ℕ) := v k - c * (-1) ^ (k + 1)
  refine ⟨integrateGrid n c (weight N c u w), rfl, integrateGrid_neg (by omega) hc hw hp, ?_, ?_, ?_⟩
  · change c * 1 + (∑ i ∈ range n, weight N c u w (node n i) * 1) / n = 1
    rw [weight_mass N c u w hn, mul_div_cancel_right₀ _ hn0]
    ring
  · intro k hk
    have eq : (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = wave (2 * k + 1) := by
      funext x
      unfold wave
      push_cast
      ring_nf
    rw [eq]
    change c * wave (2 * k + 1) (π / 4) + (∑ i ∈ range n,
      weight N c u w (node n i) * wave (2 * k + 1) (node n i)) / n = u k
    rw [odd_quarter, weight_odd N c u w hn hk, mul_div_cancel_right₀ _ hn0,
      mul_zero, zero_add]
  · intro k hk
    have eq : (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) = wave (2 * k + 2) := by
      funext x
      unfold wave
      push_cast
      ring_nf
    rw [eq]
    change c * wave (2 * k + 2) (π / 4) + (∑ i ∈ range n,
      weight N c u w (node n i) * wave (2 * k + 2) (node n i)) / n = v k
    rw [even_quarter, weight_even N c u w hn hk, mul_div_cancel_right₀ _ hn0]
    unfold w
    ring

/-- The cosine polynomial on the quarter-shifted grid realizes its own
coefficients as moments when its grid values are nonnegative and its
value at the first point is positive. -/
theorem shifted_quadrature_eval (N : ℕ) (u v : ℕ → ℝ) (P : ℝ → ℝ)
    (hP : ∀ x, P x = 1 + 2 * ∑ k ∈ range N,
      (u k * Real.cos ((4 * (k : ℝ) + 2) * x) + v k * Real.cos ((4 * (k : ℝ) + 4) * x)))
    (hw : ∀ i < 4 * N + 1, 0 ≤ P (π / 4 + π / (4 * (N : ℝ) + 1) * i))
    (hp : 0 < P (π / 4)) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f, L f = (∑ i ∈ range (4 * N + 1),
        P (π / 4 + π / (4 * (N : ℝ) + 1) * i) *
        f (π / 4 + π / (4 * (N : ℝ) + 1) * i)) / (4 * (N : ℝ) + 1)) ∧
      (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧ L (fun _ => 1) = 1 ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = u k) ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) = v k) := by
  have hwave (x : ℝ) :
      weight N 0 u (fun k => v k - 0 * (-1) ^ (k + 1)) x = P x := by
    rw [hP]
    simp only [weight, wave, zero_mul, sub_zero]
    congr 2
    refine sum_congr rfl fun k _ => ?_
    push_cast
    ring_nf
  have hw0 : ∀ i ∈ range (4 * N + 1),
      0 ≤ weight N 0 u (fun k => v k - 0 * (-1) ^ (k + 1)) (node (4 * N + 1) i) := by
    intro i hi
    rw [hwave]
    simpa [node] using hw i (mem_range.mp hi)
  have hp0 : 0 < weight N 0 u (fun k => v k - 0 * (-1) ^ (k + 1)) (node (4 * N + 1) 0) := by
    rw [hwave]
    simpa [node] using hp
  obtain ⟨L, rfl, rest⟩ := rule_of_weights N u v 0 le_rfl (Nat.lt_succ_self (4 * N)) hw0 hp0
  refine ⟨_, ?_, rest⟩
  intro f
  simp only [zero_mul, sub_zero] at hwave
  simp [integrateGrid, hwave, node]

/-- The normalized functional and its moments on the quarter-shifted grid. -/
theorem shifted_quadrature (N : ℕ) (u v : ℕ → ℝ) (P : ℝ → ℝ)
    (hP : ∀ x, P x = 1 + 2 * ∑ k ∈ range N,
      (u k * Real.cos ((4 * (k : ℝ) + 2) * x) + v k * Real.cos ((4 * (k : ℝ) + 4) * x)))
    (hw : ∀ i < 4 * N + 1, 0 ≤ P (π / 4 + π / (4 * (N : ℝ) + 1) * i))
    (hp : 0 < P (π / 4)) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧ L (fun _ => 1) = 1 ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = u k) ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) = v k) := by
  obtain ⟨L, _, moments⟩ := shifted_quadrature_eval N u v P hP hw hp
  exact ⟨L, moments⟩

/-- For a strictly convex decreasing positive sequence starting at one,
the moments of frequencies 4k + 2 vanish and those of frequencies 4k + 4
alternate in sign with magnitudes h (k + 1) at zero. Any finite list of
these moments can be perturbed continuously near zero while retaining
a normalized linear functional strictly negative on pointwise negative functions. -/
theorem quadrature (N : ℕ) (h : ℕ → ℝ) (h0 : h 0 = 1) (hp : ∀ k, 0 < h k)
    (hd : ∀ k, h (k + 1) < h k) (hc : ∀ k, h (k + 1) - h (k + 2) < h k - h (k + 1))
    (u v : ℝ → ℕ → ℝ) (cu : ∀ k, ContinuousAt (fun t => u t k) 0)
    (cv : ∀ k, ContinuousAt (fun t => v t k) 0) (u0 : ∀ k, u 0 k = 0)
    (v0 : ∀ k, v 0 k = (-1 : ℝ) ^ (k + 1) * h (k + 1)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, (∀ x, f x < 0) → L f < 0) ∧ L (fun _ => 1) = 1 ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 2) * x)) = u t k) ∧
      (∀ k < N, L (fun x => Real.cos ((4 * (k : ℝ) + 4) * x)) = v t k) := by
  let n := 4 * N + 1
  have hn : 4 * N < n := Nat.lt_succ_self _
  let c := h (N + 1)
  let w (t : ℝ) (k : ℕ) := v t k - c * (-1) ^ (k + 1)
  have good : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ range n, 0 < weight N c (u t) (w t) (node n i) := by
    rw [eventually_all_finset]
    intro i _
    have pos : 0 < weight N c (u 0) (w 0) (node n i) := by
      unfold w c
      rw [weight_zero N h h0 (u 0) (v 0) u0 v0]
      exact spectral_pos h hd hc N _
    exact (continuous_weight N c u v cu cv (node n i)).eventually (lt_mem_nhds pos)
  filter_upwards [good] with t ht
  obtain ⟨L, _, moments⟩ := rule_of_weights N (u t) (v t) c (hp _).le hn (fun i hi => (ht i hi).le)
    (ht 0 (mem_range.mpr (by omega)))
  exact ⟨L, moments⟩

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

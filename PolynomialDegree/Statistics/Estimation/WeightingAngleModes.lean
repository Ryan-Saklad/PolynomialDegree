module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleHigh
public import PolynomialDegree.Statistics.Estimation.WeightingAngleMomentProduct

@[expose] public section

/-! # The first variation as a bidiagonal operator

Each odd Chebyshev polynomial introduces one new frequency, except
at a zero of its leading multiplier. At such a pole the preceding
pivots guarantee a nonzero constant term after elimination.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {δ : ℝ} {n d j : ℕ}

def mode (k : ℕ) (θ : ℝ) := cos (2 * (k : ℝ) * θ)

theorem mode_zero : mode 0 = fun _ => 1 := by ext; simp [mode]

theorem next_wave (h : δ ∈ Set.Ioo 0 (π / 4)) (j : ℕ) :
    variationMap δ (values (wave δ (2*j+1))) =
      (√2 / 2 : ℝ) • (cos (turn δ j) • mode (j+1) - sin (turn δ j) • mode j) := by
  ext θ
  rw [pair_identity h (by exact ⟨j, rfl⟩)]
  have e : ((2*j+1 : ℕ) : ℝ) * phase δ = turn δ j + π / 4 := by
    unfold turn phase; push_cast; ring
  rw [e, sin_add, cos_add, sin_pi_div_four, cos_pi_div_four]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mode]
  push_cast
  ring_nf

theorem moment_cancel (hc : cos (turn δ j) ≠ 0) :
    cos (turn δ j) * moment δ (j+1) = sin (turn δ j) * moment δ j := by
  rw [moment, tan_eq_sin_div_cos]
  field_simp


theorem tests_of_modes (h : δ ∈ Set.Ioo 0 (π / 4))
    (hp : ∀ j < n, 0 < pivot δ j) (L : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (mom : ∀ j ≤ n, L (mode j) = moment δ j) :
    ∀ j ≤ 2*n, L (variationMap δ (oddMap (values (wave δ j)))) = 0 := by
  intro j hj
  have e : oddMap (values (wave δ j)) = (1 - (-1 : ℝ) ^ j) • values (wave δ j) := by
    ext x
    rw [odd_apply, wave_sign, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, map_smul, map_smul, smul_eq_mul]
  rcases Nat.even_or_odd j with he | ⟨k, rfl⟩
  · rw [he.neg_one_pow, sub_self, zero_mul]
  have hk : k < n := by omega
  rw [next_wave h, map_smul, map_sub, map_smul, map_smul, mom _ hk, mom _ hk.le,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, moment_cancel (regular (hp k hk)), sub_self,
    mul_zero, mul_zero]

def centered (δ : ℝ) (j : ℕ) (θ : ℝ) := mode j θ - moment δ j

theorem Realizes.zero : Realizes δ d 0 :=
  ⟨0, by simp, by simp [show values 0 = (0 : ℝ → ℝ) by ext; simp [values]]⟩

theorem Realizes.add {f g : ℝ → ℝ} (h : Realizes δ d f) (k : Realizes δ d g) :
    Realizes δ d (f + g) := by
  simpa using h.sub (k.mul (-1))


theorem Realizes.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, Realizes δ d (f i)) : Realizes δ d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Realizes.zero (δ := δ) (d := d))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem realizes_pair (h : δ ∈ Set.Ioo 0 (π / 4)) (hj : 2*j+1 ≤ d) :
    Realizes δ d (cos (turn δ j) • mode (j+1) - sin (turn δ j) • mode j) := by
  refine Realizes.unscale ?_ (show (√2 / 2 : ℝ) ≠ 0 by positivity)
  exact ⟨_, (wave_degree _ _).trans hj, next_wave h j⟩

theorem realizes_centered (h : δ ∈ Set.Ioo 0 (π / 4))
    (hc : ∀ k < j, cos (turn δ k) ≠ 0) (hj : 2*j ≤ d + 1) :
    Realizes δ d (centered δ j) := by
  induction j with
  | zero =>
    rw [show centered δ 0 = 0 by ext; simp [centered, mode_zero, moment]]
    exact .zero
  | succ j ih =>
    have nz := hc j (by omega)
    apply Realizes.unscale _ nz
    have eq : cos (turn δ j) • centered δ (j+1) =
        (cos (turn δ j) • mode (j+1) - sin (turn δ j) • mode j) +
        sin (turn δ j) • centered δ j := by
      ext θ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, centered]
      linarith only [moment_cancel nz]
    rw [eq]
    exact (realizes_pair h (by omega)).add
      ((ih (fun k hk => hc k (by omega)) (by omega)).mul _)


theorem no_past_zero (h : δ ∈ Set.Ioo 0 (π / 4)) (hp : ∀ j < n, 0 < pivot δ j)
    (pole : cos (turn δ n) = 0) (hj : j ≤ n) : sin (turn δ j) ≠ 0 := by
  intro z
  by_cases h0 : j = 0
  · have sd := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])
    simp [h0, turn, sd.ne'] at z
  have hn : 0 < pivot δ (n-j) := hp _ (by omega)
  rw [pivot, show 2 * ((n-j : ℕ) : ℝ) * phase δ = turn δ n - turn δ j by
    rw [Nat.cast_sub hj]; unfold turn; ring, cos_sub, pole, z] at hn
  simp at hn

theorem pole_gain (h : δ ∈ Set.Ioo 0 (π / 4)) (hp : ∀ j < n, 0 < pivot δ j)
    (pole : cos (turn δ n) = 0) : Gain (2*n+1) δ := by
  have down (j : ℕ) (hj : j ≤ n) : Realizes δ (2*n+1) (mode j) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      apply Realizes.unscale _ (no_past_zero h hp pole le_rfl)
      have p := realizes_pair (j := n) h le_rfl
      rw [pole, zero_smul] at p
      simpa using Realizes.zero.sub p
    | of_succ j hj ih =>
      apply Realizes.unscale _ (no_past_zero h hp pole hj.le)
      simpa only [sub_sub_cancel] using (ih.mul (cos (turn δ j))).sub
        (realizes_pair (j := j) h (by omega))
  obtain ⟨p, hd, e⟩ := (down 0 (Nat.zero_le _)).mul (-1)
  refine gain_of_descent h (by omega) p hd fun θ => ?_
  rw [e, mode_zero]
  simp

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

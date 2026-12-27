module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleToeplitz
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

@[expose] public section

/-! # A positive cosine quadrature charging a prescribed angle

For a related and stronger exact atom count in the full-rank complex case,
see Yang and Xie, arXiv:1605.02431, Theorem 1, proof following equation (8).
They subtract a maximal rank-one term at a chosen frequency. The real
cosine perturbation below may have rank two. A small positive mass suffices
for strict negativity at the prescribed angle.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Matrix Finset Real

/-- A positive definite Toeplitz sequence allows subtraction of a positive
multiple of any fixed real moment sequence through the same order. -/
theorem toeplitz_sub_posDef (c d : ℕ → ℝ) (n : ℕ) (pd : (toeplitz c n).PosDef) :
    ∃ ε : ℝ, 0 < ε ∧ (toeplitz (fun k => c k - ε * d k) n).PosDef := by
  let q (a : ℕ → ℝ) (x : Fin (n + 1) → ℝ) := x ⬝ᵥ (toeplitz a n *ᵥ x)
  have hq (a : ℕ → ℝ) : Continuous (q a) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  let f (x : Fin (n + 1) → ℝ) := q c x / (|q d x| + 1)
  have hf : Continuous f := (hq c).div ((hq d).abs.add continuous_const) fun _ => by positivity
  obtain ⟨u, hu, hmin⟩ :=
    (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  have hnu : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hpu : 0 < q c u := by
    have une : u ≠ 0 := norm_ne_zero_iff.mp (hnu ▸ one_ne_zero)
    simpa [q] using pd.dotProduct_mulVec_pos une
  let ε := f u
  have he : 0 < ε := div_pos hpu (by positivity)
  let a (k : ℕ) := c k - ε * d k
  have ha : toeplitz a n = toeplitz c n - ε • toeplitz d n := rfl
  have unit_pos (x : Fin (n + 1) → ℝ) (h : ‖x‖ = 1) : 0 < q a x := by
    have h1 : ε * (|q d x| + 1) ≤ q c x :=
      (le_div_iff₀ (by positivity)).mp (hmin (by simpa [Metric.mem_sphere, dist_zero_right] using h))
    have h2 := mul_lt_mul_of_pos_left
      ((le_abs_self (q d x)).trans_lt (lt_add_one _)) he
    have heq : q a x = q c x - ε * q d x := by
      unfold q
      rw [ha, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact sub_pos.mpr (h2.trans_le h1)
  refine ⟨ε, he, posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    unfold toeplitz
    rw [Nat.dist_comm j.val i.val]
  · intro x hx
    have h := unit_pos (‖x‖⁻¹ • x) (norm_smul_inv_norm hx)
    have hp : 0 < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
    unfold q at h
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    rw [star_trivial]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h hp.le) hp.le

/-- Restore a prescribed atom after realizing the residual moments. The
proof uses at most `n + 2` nodes, including the prescribed one. -/
theorem toeplitz_quadrature_at (c : ℕ → ℝ) (n : ℕ) (pd : (toeplitz c n).PosDef) (t : ℝ) :
    ∃ L : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : ℝ → ℝ, (∀ x, f x ≤ 0) → f t < 0 → L f < 0) ∧
      (∀ k ≤ n, L (fun x => cos (2 * (k : ℝ) * x)) = c k) := by
  let d (k : ℕ) := cos (2 * (k : ℝ) * t)
  obtain ⟨ε, he, hp⟩ := toeplitz_sub_posDef c d n pd
  obtain ⟨w, θ, hw, _, hm⟩ := toeplitz_atoms _ _ hp.posSemidef
  let L : (ℝ → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ε * f t + ∑ i, w i * f (θ i)
    map_add' := by
      intro f g
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      ring
    map_smul' := by
      intro a f
      simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_add, mul_sum]
      rw [mul_left_comm ε a]
      exact congrArg (_ + ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _) }
  refine ⟨L, fun f hf ht => ?_, fun k hk => ?_⟩
  · change ε * f t + ∑ i, w i * f (θ i) < 0
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg he ht)
      (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (hf _))
  · change ε * d k + ∑ i, w i * cos (2 * (k : ℝ) * θ i) = c k
    rw [hm k hk]
    ring

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle


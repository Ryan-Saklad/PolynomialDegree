module

public import PolynomialDegree.Statistics.Estimation.WeightingAngleHigh
public import PolynomialDegree.Statistics.Estimation.WeightingAngleGrid

@[expose] public section

/-! # The first improving degree on a fixed three-dimensional Euclidean ball

The upper and lower arguments share the same pair of Fourier modes.
The last mode supports the downward elimination at degree `4K+1`.
The positive grid matches all the lower-degree moments.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

open Real Matrix Filter Topology
open PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability
open EuclideanBall

variable {K d : ℕ}

theorem coefficient_pos (hK : 0 < K) : 0 < hidden (angle K) := by
  have := tan_positive (angle_mem hK)
  unfold hidden
  positivity

theorem no_gain (hK : 0 < K) (hd : 1 ≤ d) (top : d ≤ 4 * K) :
    NoGain d (angle K) := by
  obtain ⟨L, neg, one, odd, even⟩ := quadrature_exact K hK
  exact no_gain_of_moments hK le_rfl hd top L neg one odd even

theorem exact_threshold : ExactThreshold :=
  fun K hK => ⟨coefficient_pos hK, no_gain hK (by omega) le_rfl, resonance_gain K hK⟩

theorem unbounded_degree : UnboundedDegree := by
  intro d
  filter_upwards [eventually_ge_atTop (max d 1)] with K h
  have hK : 0 < K := by omega
  exact ⟨coefficient_pos hK, no_gain hK (by omega) (by omega), resonance_gain K hK⟩

end PolynomialDegree.Statistics.Estimation.CoupledDraws.Angle

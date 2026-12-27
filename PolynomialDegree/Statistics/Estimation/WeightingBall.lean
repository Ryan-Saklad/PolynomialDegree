module

public import PolynomialDegree.Statistics.Estimation.WeightingBallSix
public import PolynomialDegree.Statistics.Estimation.WeightingBallPerturb

@[expose] public section

/-! # The first polynomial improvement on three sites

For estimating the ordinary mean on a real Euclidean ball, with a
uniform choice of which of the first two sites to reveal, a seventh
degree polynomial gives a strict gain. All lower degrees do no better
than the best fixed weighting.
-/

noncomputable section

namespace PolynomialDegree.Statistics.Estimation.CoupledDraws

open Matrix Real PolynomialDegree.Foundations.Decision PolynomialDegree.Foundations.Probability

namespace EuclideanBall

theorem degreeSeparation : DegreeSeparation :=
  ⟨convex_domain, compact_domain, linear_ball, sixLower, sevenUpper⟩

end EuclideanBall

end PolynomialDegree.Statistics.Estimation.CoupledDraws

import CannasHarness.CodexAIGCUnnumbered17GlobalStokes
import CannasHarness.CodexAIGCUnnumbered17GeneralWedgeLeibniz

/-! Cannas da Silva §17.1, PDF107:b001. The actual integrated Hodge
adjoint on compact, boundaryless oriented manifolds in the standard real
model. The native top integral, Stokes, and graded Leibniz rule are proved
upstream; none are premises here. -/
set_option autoImplicit false
noncomputable section

open MeasureTheory Module
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch17CompactHodgeAdjoint

open Ch17CompactTopIntegral Ch17HodgeOverlap Ch17IntegratedAdjoint
  Ch17GlobalStokes Ch17GeneralWedgeLeibniz CompactEuclideanStokes Ch17VariableHodgeStar

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [T2Space M] [CompactSpace M]

/-- For adjacent degrees, the actual exterior derivative and metric
codifferential satisfy the integrated adjoint formula. -/
theorem compactTopIntegral_hodgeAdjoint {k l : ℕ}
    (ho : PositiveAtlas (Pi.basisFun ℝ (Fin (n+1))) M)
    (h : k+(l+1)=n+1) (g : RiemannianMetric (Coordinates n) M)
    (hg : MetricCoefficientsSmooth (Pi.basisFun ℝ (Fin (n+1))) g)
    (A : Form (Coordinates n) M k) (B : Form (Coordinates n) M (k+1))
    (hA : A.IsSmooth) (hB : B.IsSmooth) :
    let b := Pi.basisFun ℝ (Fin (n+1))
    let h' : (k+1)+l=n+1 := by omega
    compactTopIntegral volume b (formWedgeTo b h' A.exteriorDerivative (manifoldHodgeStar b h' g B)) =
      compactTopIntegral volume b (formWedgeTo b h A
        (manifoldHodgeStar b h g (manifoldMetricCodifferential b (by omega) g B))) :=
  compactTopIntegral_hodgeAdjoint_of_leibniz ho h g hg
    (topGradedLeibniz_all (Pi.basisFun ℝ (Fin (n+1)))) A B hA hB

#print axioms compactTopIntegral_hodgeAdjoint

end CannasHarness.Smooth.Ch17CompactHodgeAdjoint

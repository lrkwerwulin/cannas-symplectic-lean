import CannasHarness.Chapter17ActualHopfSmoothProduct

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
open scoped Manifold ContDiff

namespace Audit.OriginalCannasHopfRealProduct
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo (X3 actualStereoFromAmbient)

attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def rawOriginalHopfSmoothProduct :
    Diffeomorph (𝓘(ℝ,EuclideanSpace ℂ (Fin 2))) ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,X3)))
      (Quotient hopfDilationSetoid)
      (AddCircle (1:ℝ) × ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∞ :=
  hopfRealProductDiffeomorph

theorem rawOriginalHopfCircleCoordinate (z : EuclideanSpace ℂ (Fin 2)) (hz : z ≠ 0) :
    (rawOriginalHopfSmoothProduct (hopfProjection ⟨z,hz⟩)).1 =
      (↑(Real.log ‖z‖ / Real.log 2) : AddCircle (1:ℝ)) :=
  congrArg Prod.fst (hopfRealProductDiffeomorph_projection ⟨z,hz⟩)

theorem rawOriginalHopfFourSphereCoordinates (z : EuclideanSpace ℂ (Fin 2)) (hz : z ≠ 0) :
    let u : EuclideanSpace ℝ (Fin 4) := (rawOriginalHopfSmoothProduct (hopfProjection ⟨z,hz⟩)).2
    u 0 = ‖z‖⁻¹ * (z 0).re ∧ u 1 = ‖z‖⁻¹ * (z 0).im ∧
    u 2 = ‖z‖⁻¹ * (z 1).re ∧ u 3 = ‖z‖⁻¹ * (z 1).im := by
  change let u : EuclideanSpace ℝ (Fin 4) := (hopfRealProductDiffeomorph (hopfProjection ⟨z,hz⟩)).2
    u 0 = ‖z‖⁻¹ * (z 0).re ∧ u 1 = ‖z‖⁻¹ * (z 0).im ∧
    u 2 = ‖z‖⁻¹ * (z 1).re ∧ u 3 = ‖z‖⁻¹ * (z 1).im
  rw [hopfRealProductDiffeomorph_projection]
  dsimp only
  rw [hopfUnitSphereRealHomeomorph_direction]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem rawOriginalHopfSmoothMatchedInverse (a s : ℝ) (hs : s^2=1) (x : ℝ × X3)
    (hx : x ∈ (hopfRealProductChart a s hs).target) :
    hopfComplexChart a (rawOriginalHopfSmoothProduct.symm ((hopfRealProductChart a s hs).symm x)) =
      ((Real.exp (x.1 * Real.log 2) : ℝ) : ℂ) • hopfCombineComplex (actualStereoFromAmbient s x.2) :=
  hopfProductInverseCoordinates a s hs hx

#print axioms rawOriginalHopfSmoothProduct
#print axioms rawOriginalHopfCircleCoordinate
#print axioms rawOriginalHopfFourSphereCoordinates
#print axioms rawOriginalHopfSmoothMatchedInverse
end Audit.OriginalCannasHopfRealProduct


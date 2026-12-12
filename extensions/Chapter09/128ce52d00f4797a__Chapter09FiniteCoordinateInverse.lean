import CannasHarness.Chapter09NativeCoordinateDerivative
import CannasHarness.Chapter09NativeNearIdentityInverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Uniformity
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09FiniteCoordinateInverse
open Ch09FiniteNativeChartBalls Ch09NativeCoordinateDerivative Ch09NativeNearIdentityInverse
variable {E N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [UniformSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
  [CompactSpace N] [T2Space N]
local notation "IE" => 𝓘(ℝ,E)

/-- A constructed finite family of genuine coordinate balls and a constructed
uniform point-neighborhood force an ACTUAL native smooth global inverse
from TRUE derivative bounds. No injectivity, graph, local inverse, derivative
linear equivalence or surjectivity is supplied.

This is not yet the historical C1Near criterion: the remaining step must
realize these finitely many coordinate bounds by a compact tangent test and
a genuine tangent entourage. -/
theorem finite_coordinate_inverse :
    ∃ D : Finset (BallData (E := E) (N := N)),
      (∀ p : N, ∃ d ∈ D, p ∈ small d) ∧
      ∃ A ∈ 𝓤 N, ∀ f : N → N, ContMDiff IE IE ∞ f →
        (∀ d ∈ D, ∀ x ∈ coordinateDomain d,
          f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source) →
        (∀ d ∈ D, ∀ x ∈ coordinateDomain d,
          ‖fderiv ℝ (coordinateMap d f) x - ContinuousLinearMap.id ℝ E‖ ≤ (1/2 : ℝ)) →
        (∀ p, (f p,p) ∈ A) →
        ∃ φ : N ≃ₘ⟮IE,IE⟯ N, (φ : N → N) = f := by
  classical
  obtain ⟨D,hDC⟩ := exists_finite_cover (E := E) (N := N)
  let U : ↥D → Set N := fun d => small d.val
  have hU : ∀ d, IsOpen (U d) := fun d => small_open d.val
  have hCover : (univ : Set N) ⊆ ⋃ d, U d := by
    intro p _
    obtain ⟨d,hd,hp⟩ := hDC p
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,hp⟩
  obtain ⟨A,hA,hAI⟩ := native_inverse_from_local_estimates (E := E) U hU hCover
  refine ⟨D,hDC,A,hA,?_⟩
  intro f hf hImage hBound hNear
  apply hAI f hf
  · intro p
    obtain ⟨d,hd,hp⟩ := hDC p
    exact native_derivative_injective d f hf (hImage d hd) (hBound d hd) p hp
  · intro d
    exact small_injOn d.val f hf (hImage d.val d.property) (hBound d.val d.property)
  · exact hNear

#print axioms finite_coordinate_inverse
end CannasHarness.Smooth.Ch09FiniteCoordinateInverse

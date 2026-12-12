import CannasHarness.Chapter28LocalRadialPrimitive

/-! True local exactness of the ORIGINAL section pullback in the general
regular toric moment product, on a smaller actual ordinary convex ball. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentBasePrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentBaseClosed
open CannasHarness.Chapter28LocalRadialPrimitive
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}

/-- The actual radial Bochner-integral primitive of the original base form. -/
def momentBasePrimitive (C : EquivariantMomentProduct ψ μ p) (w : SymplecticForm E M)
    (ξ₀ ξ : D →L[ℝ] ℝ) : (D →L[ℝ] ℝ) →L[ℝ] ℝ := radialPrimitive (baseCoefficient C w) ξ₀ ξ

/-- No primitive, closedness or alternative base coefficient is supplied.
The one-form is defined by the actual integral, and vanishes at its center. -/
theorem exists_ball_momentBasePrimitive (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (ξ₀ : D →L[ℝ] ℝ) (hξ₀ : ξ₀ ∈ C.U) :
    ∃ r : ℝ, 0 < r ∧ ball ξ₀ r ⊆ C.U ∧
      ContDiffOn ℝ ∞ (momentBasePrimitive C w ξ₀) (ball ξ₀ r) ∧
      (∀ ξ ∈ ball ξ₀ r, ∀ α β : D →L[ℝ] ℝ,
        fderiv ℝ (momentBasePrimitive C w ξ₀) ξ α β -
          fderiv ℝ (momentBasePrimitive C w ξ₀) ξ β α =
            Form.eval₂ (baseTwoForm C w) ξ α β) ∧
      momentBasePrimitive C w ξ₀ ξ₀ = 0 := by
  exact exists_ball_radialPrimitive (baseCoefficient C w) C.base_open
    (baseCoefficient_contDiffOn C w) (fun _ hξ ↦ baseCoefficient_extDeriv_eq_zero C w hξ) ξ₀ hξ₀

end CannasHarness.Chapter28MomentBasePrimitive

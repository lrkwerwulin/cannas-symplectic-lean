import CannasHarness.HW23ActualBookMovingHaarCurvature

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
theorem raw_book_moving_literal_dtheta_is_horizontal (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : hw23ActualBookMovingOpen h) (v : Fin 2 → E) (j : Fin 2)
    (hj : v j = circleOrbitField IM (hw23ActualBookMovingOpen h) p) :
    evaluateExteriorTuple 2 v ((nativeExteriorDerivative (hw23ActualBookMovingOpen h) 1
      (hw23ActualBookMovingHaarOne h).val.val) p) = 0 := by
  rw [← hw23ActualBookMovingHaarCurvature_eq_d h]
  exact hw23ActualBookMovingHaarCurvature_horizontal h p v j hj

theorem raw_book_moving_literal_d_dtheta_is_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    nativeExteriorDerivative U 2
      (nativeExteriorDerivative U 1 (hw23ActualBookMovingHaarOne h).val.val) = 0 := by
  dsimp only
  rw [← hw23ActualBookMovingHaarCurvature_eq_d h]
  exact hw23ActualBookMovingHaarCurvature_closed h

#print axioms raw_book_moving_literal_dtheta_is_horizontal
#print axioms raw_book_moving_literal_d_dtheta_is_zero
end CannasHarness.HW23

import CannasHarness.HW23ActualBookMovingHaarOne
import CannasHarness.HW23ActualHaarNativeCurvatureUpstairs

/-! The literal dθ on the genuine nonfixed open set. Only original
Cartan identities on invariant forms are used; no free quotient or
principal bundle is constructed or assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- The actual invariant ordinary exterior differential of the earlier moving
connection, retained on the same open manifold even with stabilizers. -/
def hw23ActualBookMovingHaarCurvature (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    formDegree IM U (invariantForms IM U) 2 := by
  let U := hw23ActualBookMovingOpen h
  let t := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
  let a := hw23ActualBookMovingHaarOne h
  exact ⟨actualCartanOrdinary U t a.val,
    nativeOrdinaryD_degree U (circleRotation_C2_of_nativeTime U t) a.property⟩

theorem hw23ActualBookMovingHaarCurvature_eq_d (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    (hw23ActualBookMovingHaarCurvature h).val.val =
      nativeExteriorDerivative (hw23ActualBookMovingOpen h) 1
        (hw23ActualBookMovingHaarOne h).val.val := by
  let U := hw23ActualBookMovingOpen h
  let t := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
  let r := circleRotation_C2_of_nativeTime U t
  let a := hw23ActualBookMovingHaarOne h
  exact congrArg Subtype.val (nativeOrdinaryD_eq_sameDegree U r 1 a.val a.property)

theorem hw23ActualBookMovingHaarCurvature_insert_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    let t := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
    actualCartanContraction U t (hw23ActualBookMovingHaarCurvature h).val = 0 := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let t := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
  let a := hw23ActualBookMovingHaarOne h
  have hi : actualCartanContraction U t a.val = 1 := hw23ActualBookMovingHaarOne_insert h
  have hm := actualCartanMixed_anticommute U t a.val
  rw [hi, hw23ActualCartanOrdinary_one t] at hm
  exact neg_eq_zero.mp hm.symm

theorem hw23ActualBookMovingHaarCurvature_horizontal (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    hw23OriginalHorizontal (hw23ActualBookMovingHaarCurvature h) := by
  apply (hw23OriginalHorizontal_iff_insert (hw23ActualBookMovingHaarCurvature h)).mpr
  intro p
  exact congrArg (fun a : invariantForms IM (hw23ActualBookMovingOpen h) => a.val p)
    (hw23ActualBookMovingHaarCurvature_insert_zero h)

theorem hw23ActualBookMovingHaarCurvature_closed (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    nativeExteriorDerivative (hw23ActualBookMovingOpen h) 2
      (hw23ActualBookMovingHaarCurvature h).val.val = 0 := by
  let U := hw23ActualBookMovingOpen h
  let t := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
  let r := circleRotation_C2_of_nativeTime U t
  let a := hw23ActualBookMovingHaarOne h
  let b := hw23ActualBookMovingHaarCurvature h
  have hs := actualCartanOrdinary_square_full U t a.val
  change nativeOrdinaryD U r b.val = 0 at hs
  rw [nativeOrdinaryD_eq_sameDegree U r 2 b.val b.property] at hs
  exact congrArg Subtype.val hs

#print axioms hw23ActualBookMovingHaarCurvature_eq_d
#print axioms hw23ActualBookMovingHaarCurvature_insert_zero
#print axioms hw23ActualBookMovingHaarCurvature_horizontal
#print axioms hw23ActualBookMovingHaarCurvature_closed
end CannasHarness.HW23

import CannasHarness.HW23ActualBookMovingRestrictForms

/-! True ordinary d commutes with the original open pullback on each
actual pure degree. Neither closedness on the open locus nor a supplied
naturality law is taken as input. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M

theorem hw23ActualBookMovingRestrictForms_ordinaryD
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : Forms) (ha : a ∈ formDegree IM M Forms n) :
    hw23ActualBookMovingRestrictForms h (actualCartanOrdinary M (hw23StockCircle_time_smooth h) a) =
      actualCartanOrdinary (hw23ActualBookMovingOpen h)
        (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h))
        (hw23ActualBookMovingRestrictForms h a) := by
  let U := hw23ActualBookMovingOpen h
  let i : U → M := Subtype.val
  let P := hw23ActualExteriorPullback (E:=E) (F:=E) i
  let R := hw23ActualBookMovingRestrictForms h
  let tM := hw23StockCircle_time_smooth h
  let tU := hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)
  let dM := actualCartanOrdinary M tM
  let dU := actualCartanOrdinary U tU
  have hi : ContMDiff IM IM ∞ i := contMDiff_subtype_val
  have hR : R a ∈ formDegree IM U (invariantForms IM U) n :=
    hw23ActualBookMovingRestrictForms_grade h a ha
  have hm : (dM a).val = nativeExteriorDerivative M n a.val :=
    congrArg Subtype.val (nativeOrdinaryD_eq_sameDegree M
      (circleRotation_C2_of_nativeTime M tM) n a ha)
  have hu : (dU (R a)).val = nativeExteriorDerivative U n (R a).val :=
    congrArg Subtype.val (nativeOrdinaryD_eq_sameDegree U
      (circleRotation_C2_of_nativeTime U tU) n (R a) hR)
  have he : nativeExteriorDerivative U n (R a).val =
      P (nativeExteriorDerivative M n a.val) :=
    hw23NativeExteriorDerivative_truePullback n i hi a.val a.property.1
  apply Subtype.ext
  change P (dM a).val = (dU (R a)).val
  exact (congrArg P hm).trans (he.symm.trans hu.symm)

#print axioms hw23ActualBookMovingRestrictForms_ordinaryD
end CannasHarness.HW23

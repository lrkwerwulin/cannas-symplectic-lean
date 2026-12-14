import CannasHarness.HW20ActualRowPointwiseDescent
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Coefficient of the same descended HW20(1) tensor in every genuine
quotient window, computed as the pullback of the constant original
rectangular form by the native physical matrix section. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowPointwiseDescent

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "R" => Matrix ι κ ℂ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IR" => (𝓘(ℝ,R))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- True native coefficient of the same bundled descended tensor under
any genuine quotient coordinate inverse, at its actual point. -/
def actualRowQuotientFormInChart (C : OpenPartialHomeomorph Q E) :
    E → E [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x ↦ (actualRowQuotientPointwiseTwoForm (C.symm x)).compContinuousLinearMap
    (mfderiv IQ IQ (C.symm : E → Q) x)

/-- Actual row representative of a true chart parameter. -/
def actualRowQuotientCoordinateSection (_w : ActualRowSaturatedSliceWindow A d e) : E → Z :=
  actualRowGaugeSliceParameter A d ∘ (actualNativeRowHorizontalEquiv A).symm

/-- Its actual original ambient matrix, not a separate reconstructed
function. -/
def actualRowQuotientCoordinateMatrix (w : ActualRowSaturatedSliceWindow A d e) : E → R :=
  (Subtype.val : Z → R) ∘ actualRowQuotientCoordinateSection w

theorem actualRowQuotientCoordinateSection_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContMDiffOn IQ IM ∞ (actualRowQuotientCoordinateSection w)
      (actualRowQuotientFixedChart w).target := by
  let L := actualNativeRowHorizontalEquiv A
  exact (actualRowSaturatedSliceSection_smooth w).comp L.symm.contDiff.contMDiff.contMDiffOn
    (fun _ ht ↦ (Set.ext_iff.mp (actualRowQuotientFixedChart_target w) _).mp ht)

theorem actualRowQuotientCoordinateMatrix_smooth (w : ActualRowSaturatedSliceWindow A d e) :
    ContDiffOn ℝ ∞ (actualRowQuotientCoordinateMatrix w) (actualRowQuotientFixedChart w).target :=
  ((actualRowLevel_inclusion_smooth ι κ).comp_contMDiffOn
    (actualRowQuotientCoordinateSection_smooth w)).contDiffOn

theorem actualRowQuotientCoordinateSection_project (w : ActualRowSaturatedSliceWindow A d e)
    (x : E) (hx : x ∈ (actualRowQuotientFixedChart w).target) :
    actualRowOrbitProject (actualRowQuotientCoordinateSection w x) =
      (actualRowQuotientFixedChart w).symm x :=
  (actualRowQuotientFixedChart_symm_project w x
    ((Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx)).symm

/-- Literal coefficient equality on the actual whole open chart target:
apply the constant original signed CAM to both actual derivatives of
the physical matrix section. -/
theorem actualRowQuotientFormInChart_eq (w : ActualRowSaturatedSliceWindow A d e) (x : E)
    (hx : x ∈ (actualRowQuotientFixedChart w).target) :
    actualRowQuotientFormInChart (actualRowQuotientFixedChart w) x =
      (actualRectangularStandardForm ι κ).compContinuousLinearMap
        (fderiv ℝ (actualRowQuotientCoordinateMatrix w) x) := by
  let C := actualRowQuotientFixedChart w
  let S := actualRowQuotientCoordinateSection w
  let P : Z → Q := actualRowOrbitProject
  let B := S x
  let D : E →L[ℝ] M := mfderiv IQ IM S x
  have hN := C.open_target.mem_nhds hx
  have hs : MDifferentiableAt IQ IM S x :=
    ((actualRowQuotientCoordinateSection_smooth w).contMDiffAt hN).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt IM IQ P B :=
    (actualRowQuotientProject_smooth B).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IM IR (Subtype.val : Z → R) B :=
    (actualRowInclusion_hasMFDerivAt B).mdifferentiableAt
  have hQ : P ∘ S =ᶠ[𝓝 x] C.symm := by
    filter_upwards [hN] with y hy
    exact actualRowQuotientCoordinateSection_project w y hy
  have hj : mfderiv IQ IQ (C.symm : E → Q) x = (actualRowQuotientDifferential B).comp D :=
    hQ.mfderiv_eq.symm.trans (mfderiv_comp x hp hs)
  have hs' : fderiv ℝ (actualRowQuotientCoordinateMatrix w) x =
      (actualRowInclusionDifferential B).comp D := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hi hs
  apply nativeRowTwoForm_ext
  intro u v
  change ((actualRowQuotientPointwiseTwoForm (C.symm x)).compContinuousLinearMap
    (mfderiv IQ IQ (C.symm : E → Q) x)) ![u,v] = _
  have hL := congrArg (fun T : E →L[ℝ] E ↦
    ((actualRowQuotientPointwiseTwoForm (C.symm x)).compContinuousLinearMap T) ![u,v]) hj
  refine hL.trans ?_
  rw [← actualRowQuotientCoordinateSection_project w x hx,nativeRowTwoForm_comp_eval,
    hs',nativeRowTwoForm_comp_eval]
  change actualRowQuotientPointwiseTwoForm (actualRowOrbitProject B)
    ![actualRowQuotientDifferential B (D u),actualRowQuotientDifferential B (D v)] =
    actualRectangularStandardForm ι κ ![actualRowInclusionDifferential B (D u),
      actualRowInclusionDifferential B (D v)]
  rw [actualRowQuotientPointwiseTwoForm_pullback_eval,actualRowRestrictedTwoForm_eval]

#print axioms actualRowQuotientFormInChart
#print axioms actualRowQuotientCoordinateSection_smooth
#print axioms actualRowQuotientCoordinateMatrix_smooth
#print axioms actualRowQuotientCoordinateSection_project
#print axioms actualRowQuotientFormInChart_eq
end CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates

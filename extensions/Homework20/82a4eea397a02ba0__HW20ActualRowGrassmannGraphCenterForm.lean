import CannasHarness.HW20ActualRowQuotientFormCoordinates
import CannasHarness.HW20ActualRowRestrictedRadical
import CannasHarness.HW20ActualRowGrassmannGraphLocalChart
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! The exact coefficient of the existing descended HW20(1) two-form
at the center of the actual row graph chart. We use the original
pullback, physical section, and graph first jet. No alternate
symplectic form or complex-structure assertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphCenterForm

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientAtlas
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowRestrictedForm
open CannasHarness.Smooth.HW20ActualRowRestrictedRadical
open CannasHarness.Smooth.HW20ActualRowRestrictedInvariant
open CannasHarness.Smooth.HW20ActualRowQuotientFormCoordinates
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphChartJet
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "R" => Matrix ι κ ℂ
local notation "Jidx" => ActualRowComplementIndex ι κ
local notation "W" => Matrix ι Jidx ℂ
local notation "IW" => (𝓘(ℝ,W))
local instance quotientCharted : ChartedSpace W Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

private theorem fixedChart_zero_target (w : ActualRowSaturatedSliceWindow A d e) :
    (0 : W) ∈ (actualRowQuotientFixedChart w).target := by
  obtain ⟨hs,h0⟩ := actualRowGraphChart_center w
  exact h0 ▸ (actualRowQuotientFixedChart w).map_source hs

private theorem fixedChart_symm_zero (w : ActualRowSaturatedSliceWindow A d e) :
    (actualRowQuotientFixedChart w).symm (0 : W) = actualRowOrbitProject A := by
  obtain ⟨hs,h0⟩ := actualRowGraphChart_center w
  rw [← h0,(actualRowQuotientFixedChart w).left_inv hs]

/-- The actual old fixed chart coefficient at its center. The lift
of each vector is the physical gauge section jet from the verified
horizontal row coordinates; the earlier horizontal trace identity
is used directly. -/
theorem actualRowFixedChartForm_center (w : ActualRowSaturatedSliceWindow A d e) (U V : W) :
    actualRowQuotientFormInChart (actualRowQuotientFixedChart w) 0 ![U,V] =
      actualRectangularStandardForm ι Jidx ![U,V] := by
  let L := actualNativeRowHorizontalEquiv A
  let I := actualRowInclusionDifferential A
  let D := (I.comp (actualRowOrbitRetraction A).ker.subtypeL).comp L.symm.toContinuousLinearMap
  have h0 : L.symm 0 = 0 := map_zero _
  have hs : HasFDerivAt (fun x ↦ (actualRowGaugeSliceParameter A d x).val)
      (I.comp (actualRowOrbitRetraction A).ker.subtypeL) (L.symm 0) := by
    rw [h0]
    exact actualRowGaugeSliceParameter_jet A d
  have hd : HasFDerivAt (actualRowQuotientCoordinateMatrix w) D 0 :=
    hs.comp 0 L.symm.toContinuousLinearMap.hasFDerivAt
  rw [actualRowQuotientFormInChart_eq w 0 (fixedChart_zero_target w),hd.fderiv,
    nativeRowTwoForm_comp_eval]
  change actualRectangularStandardForm ι κ ![I (L.symm U).val,I (L.symm V).val] = _
  rw [← actualRowRestrictedTwoForm_eval]
  exact actualRowRestrictedTwoForm_horizontal A U V

variable {w : ActualRowSaturatedSliceWindow A d e}

theorem actualRowGraphCoordinateInverse_symm_zero (a : ActualRowGraphCoordinateInverse w) :
    a.chart.symm (0 : W) = 0 := by
  have hz : a.chart (0 : W) = 0 := by rw [a.formula,actualRowGraphChart_zero]
  exact (congrArg (a.chart.symm : W → W) hz.symm).trans (a.chart.left_inv a.zero_source)

/-- Derivative of the genuine local graph inverse, not the identity
of functions or a formal negation of a coordinate. -/
theorem actualRowGraphCoordinateInverse_center_jet (a : ActualRowGraphCoordinateInverse w) :
    HasFDerivAt (a.chart.symm : W → W) (ContinuousLinearMap.id ℝ W) 0 := by
  let L := ContinuousLinearEquiv.refl ℝ W
  have hz : a.chart (0 : W) = 0 := by rw [a.formula,actualRowGraphChart_zero]
  have ht : (0 : W) ∈ a.chart.target := hz ▸ a.chart.map_source a.zero_source
  have hd : HasFDerivAt (a.chart : W → W) L.toContinuousLinearMap (a.chart.symm 0) := by
    rw [actualRowGraphCoordinateInverse_symm_zero a,a.formula]
    exact actualRowGraphInQuotientChart_jet w
  exact a.chart.hasFDerivAt_symm (f' := L) ht hd

theorem actualRowLocalGraphChart_inverse_zero (a : ActualRowGraphCoordinateInverse w) :
    (actualRowGrassmannLocalGraphChart a).symm (0 : W) = actualRowOrbitProject A := by
  change (actualRowQuotientFixedChart w).symm (a.chart.symm 0) = _
  rw [actualRowGraphCoordinateInverse_symm_zero a,fixedChart_symm_zero]

theorem actualRowLocalGraphChart_inverse_center_mfderiv (a : ActualRowGraphCoordinateInverse w) :
    mfderiv IW IW ((actualRowGrassmannLocalGraphChart a).symm : W → Q) 0 =
      mfderiv IW IW ((actualRowQuotientFixedChart w).symm : W → Q) 0 := by
  letI := actualRowOrbit_isManifold ι κ
  let C := actualRowQuotientFixedChart w
  have hz : a.chart.symm (0 : W) = 0 := actualRowGraphCoordinateInverse_symm_zero a
  have hmd : MDifferentiableAt IW IW C.symm (a.chart.symm 0) := by
    rw [hz]
    exact (contMDiffAt_symm_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w)
      (fixedChart_zero_target w)).mdifferentiableAt (by simp)
  have hd := actualRowGraphCoordinateInverse_center_jet a
  have hDA : mfderiv IW IW (a.chart.symm : W → W) 0 = ContinuousLinearMap.id ℝ W :=
    hd.hasMFDerivAt.mfderiv
  let D : W →L[ℝ] W := mfderiv IW IW (C.symm : W → Q) 0
  have he : mfderiv IW IW (C.symm ∘ a.chart.symm) 0 = D.comp (ContinuousLinearMap.id ℝ W) := by
    rw [mfderiv_comp _ hmd hd.hasMFDerivAt.mdifferentiableAt,hz,hDA]
  exact he.trans (ContinuousLinearMap.comp_id D)

/-- The original signed reduced form is positive in the row convention
at the actual graph-chart center, not by definition of that chart. -/
theorem actualRowLocalGraphForm_center (a : ActualRowGraphCoordinateInverse w) (U V : W) :
    actualRowQuotientFormInChart (actualRowGrassmannLocalGraphChart a) 0 ![U,V] =
      actualRectangularStandardForm ι Jidx ![U,V] := by
  rw [← actualRowFixedChartForm_center w U V]
  simp only [actualRowQuotientFormInChart,actualRowLocalGraphChart_inverse_zero,
    fixedChart_symm_zero,actualRowLocalGraphChart_inverse_center_mfderiv]

theorem actualRowLocalGraphForm_center_self_phase (a : ActualRowGraphCoordinateInverse w) (U : W) :
    actualRowQuotientFormInChart (actualRowGrassmannLocalGraphChart a) 0 ![U,Complex.I • U] =
      ∑ j : Jidx, ∑ i : ι, Complex.normSq (U i j) := by
  rw [actualRowLocalGraphForm_center,actualRectangularStandardForm_self_phase]

#print axioms actualRowFixedChartForm_center
#print axioms actualRowGraphCoordinateInverse_symm_zero
#print axioms actualRowGraphCoordinateInverse_center_jet
#print axioms actualRowLocalGraphChart_inverse_zero
#print axioms actualRowLocalGraphChart_inverse_center_mfderiv
#print axioms actualRowLocalGraphForm_center
#print axioms actualRowLocalGraphForm_center_self_phase
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphCenterForm

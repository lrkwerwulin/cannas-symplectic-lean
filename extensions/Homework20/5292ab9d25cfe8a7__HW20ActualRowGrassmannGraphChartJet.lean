import CannasHarness.HW20ActualRowGrassmannGraphJet

/-! The genuine quotient chart reads the original regular graph
parameter near its original center. Its actual graph-coordinate
derivative is the identity in the verified common model.
No inverse graph chart, global Grassmann smoothness or Kähler claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Function Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannGraphChartJet

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowIntrinsic
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientProjection
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "R" => Matrix ι κ ℂ
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IW" => (𝓘(ℝ,W))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}

/-- Read the actual stock quotient graph datum in the actual fixed
quotient coordinates. Values off the genuine graph open are unused
and default to zero. -/
def actualRowGraphInQuotientChart (w : ActualRowSaturatedSliceWindow A d e) (x : W) : W := by
  classical
  exact if h : (actualRowQuotientFixedChart w).symm x ∈ actualRowGraphOrbitWindow A then
    actualRowGraphOrbitParameter A ⟨(actualRowQuotientFixedChart w).symm x,h⟩
  else 0

private theorem actualRowGraphFixedChart_zero_target (w : ActualRowSaturatedSliceWindow A d e) :
    0 ∈ (actualRowQuotientFixedChart w).target := by
  let C := actualRowQuotientFixedChart w
  have hA := actualRowSaturatedSliceNeighborhood_center A d e w
  have hr : actualRowSaturationReadout w A = 0 := by
    apply actualRowSaturationReadout_eq w A hA 0 w.zero_horizontal 1
    rw [actualRowGaugeSliceParameter_center,CannasHarness.Smooth.HW20ActualUnitaryOrbitJet.actualUnitaryOrbit_one]
  have h0 : C (actualRowOrbitProject A) = 0 := by
    change actualRowQuotientFixedChart w (actualRowOrbitProject A) = 0
    rw [actualRowQuotientProject_chart_readout w A hA,hr,map_zero]
  exact h0 ▸ C.map_source (actualRowQuotientProject_mem_source w A hA)

/-- The true graph datum agrees near the actual center with the graph
readout of the actual physical slice. -/
theorem actualRowGraphInQuotientChart_germ (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowGraphInQuotientChart w =ᶠ[𝓝 (0 : W)]
      (actualRowGraphParameter A ∘ actualRowGaugeSliceParameter A d ∘
        (actualNativeRowHorizontalEquiv A).symm) := by
  classical
  let C := actualRowQuotientFixedChart w
  let L := actualNativeRowHorizontalEquiv A
  let f : W → Z := actualRowGaugeSliceParameter A d ∘ L.symm
  have h0 : (0 : W) ∈ C.target := actualRowGraphFixedChart_zero_target w
  have hf0 : f 0 = A := by
    change actualRowGaugeSliceParameter A d (L.symm 0) = A
    rw [map_zero,actualRowGaugeSliceParameter_center]
  have hfOn : ContMDiffOn IW IM ∞ f C.target :=
    (actualRowSaturatedSliceSection_smooth w).comp L.symm.contDiff.contMDiff.contMDiffOn
      (fun x hx ↦ (Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx)
  have hf := (hfOn.contMDiffAt (C.open_target.mem_nhds h0)).continuousAt
  have ho : f ⁻¹' actualRowGraphWindow A ∈ 𝓝 (0 : W) := hf.preimage_mem_nhds
    ((actualRowGraphWindow_open A).mem_nhds (hf0.symm ▸ actualRowGraphWindow_center A))
  filter_upwards [C.open_target.mem_nhds h0,ho] with x hx hb
  have hu : L.symm x ∈ w.horizontal :=
    (Set.ext_iff.mp (actualRowQuotientFixedChart_target w) x).mp hx
  have hq : C.symm x = actualRowOrbitProject (f x) :=
    actualRowQuotientFixedChart_symm_project w x hu
  have hb' : f x ∈ actualRowGraphWindow A := hb
  have hh : actualRowOrbitProject (f x) ∈ actualRowGraphOrbitWindow A := ⟨f x,hb',rfl⟩
  change (if h : C.symm x ∈ actualRowGraphOrbitWindow A then
    actualRowGraphOrbitParameter A ⟨C.symm x,h⟩ else 0) = actualRowGraphParameter A (f x)
  rw [hq,dif_pos hh]
  exact actualRowGraphOrbitParameter_class A (f x) hb'

/-- Native first jet of the actual regular graph readout on the same
original quotient, in its true fixed real matrix coordinates. -/
theorem actualRowGraphInQuotientChart_jet (w : ActualRowSaturatedSliceWindow A d e) :
    HasFDerivAt (actualRowGraphInQuotientChart w) (ContinuousLinearMap.id ℝ W) 0 := by
  let L := actualNativeRowHorizontalEquiv A
  let I := actualRowInclusionDifferential A
  let F : W → R := fun x ↦ (actualRowGaugeSliceParameter A d (L.symm x)).val
  let K := (I.comp ((actualRowOrbitRetraction A).ker.subtypeL)).comp L.symm.toContinuousLinearMap
  have hL : L.symm 0 = 0 := map_zero _
  have hF0 : F 0 = A.val := by
    change (actualRowGaugeSliceParameter A d (L.symm 0)).val = A.val
    rw [hL,actualRowGaugeSliceParameter_center]
  have hF₁ := actualRowGaugeSliceParameter_jet A d
  have hF : HasFDerivAt F K 0 :=
    (hL.symm ▸ hF₁).comp 0 L.symm.toContinuousLinearMap.hasFDerivAt
  have hG : HasFDerivAt (actualRowGraphAmbient A) (actualRowGraphLinearReadout A) (F 0) :=
    hF0.symm ▸ actualRowGraphAmbient_jet A
  have hComp := hG.comp 0 hF
  have hK : (actualRowGraphLinearReadout A).comp K = ContinuousLinearMap.id ℝ W := by
    apply ContinuousLinearMap.ext
    intro x
    change actualRowGraphLinearReadout A (I (L.symm x).val) = x
    rw [actualRowGraphLinearReadout_apply,← actualNativeRowHorizontalEquiv_apply]
    exact L.apply_symm_apply x
  rw [hK] at hComp
  exact hComp.congr_of_eventuallyEq (actualRowGraphInQuotientChart_germ w)

#print axioms actualRowGraphInQuotientChart_germ
#print axioms actualRowGraphInQuotientChart_jet
end CannasHarness.Smooth.HW20ActualRowGrassmannGraphChartJet

import CannasHarness.HW20ActualRowQuotientProductJet
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Exact native vertical kernel for HW20(1), on the original physical
row level and its stock orbit quotient. This is an identification with
the true identity-point unitary orbit jet, not a rank comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

noncomputable section
open Function Set Filter Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientOrbitKernel

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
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
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowQuotientProductJet

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local notation "N" => ActualRowFixedModel ι ι
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "IM" => (𝓘(ℝ,M))
local notation "IQ" => (𝓘(ℝ,E))
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ
local instance quotientCharted : ChartedSpace E Q := actualRowOrbitChartedSpace ι κ

variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart A}
  {e : ActualRowActionSliceCoordinateChart A d}
local notation "H" => ActualRowHorizontal A
local notation "IT" => (𝓘(ℝ,H × N))

/-- True derivative of this actual quotient chart at its physical
row's quotient point in the previously verified native atlas. -/
def actualRowQuotientChartDifferential (w : ActualRowSaturatedSliceWindow A d e) :
    E →L[ℝ] E :=
  mfderiv IQ IQ (actualRowQuotientFixedChart w : Q → E) (actualRowOrbitProject A)

private theorem chart_center_source (w : ActualRowSaturatedSliceWindow A d e) :
    actualRowOrbitProject A ∈ (actualRowQuotientFixedChart w).source :=
  actualRowQuotientProject_mem_source w A (actualRowSaturatedSliceNeighborhood_center A d e w)

theorem actualRowQuotientChartDifferential_injective (w : ActualRowSaturatedSliceWindow A d e) :
    Injective (actualRowQuotientChartDifferential w) := by
  let q := actualRowOrbitProject A
  let C := actualRowQuotientFixedChart w
  have hq : q ∈ C.source := chart_center_source w
  have hC : MDifferentiableAt IQ IQ C q :=
    (contMDiffAt_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w) hq).mdifferentiableAt
      (by simp)
  have hInv : MDifferentiableAt IQ IQ C.symm (C q) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w)
      (C.map_source hq)).mdifferentiableAt (by simp)
  have hEq : C.symm ∘ C =ᶠ[𝓝 q] (id : Q → Q) := by
    filter_upwards [C.open_source.mem_nhds hq] with q' hq'
    exact C.left_inv hq'
  have hComp : (mfderiv IQ IQ C.symm (C q)).comp (actualRowQuotientChartDifferential w) =
      ContinuousLinearMap.id ℝ E :=
    (mfderiv_comp q hInv hC).symm.trans (hEq.mfderiv_eq.trans mfderiv_id)
  have hLeft : LeftInverse (mfderiv IQ IQ C.symm (C q)) (actualRowQuotientChartDifferential w) :=
    fun v ↦ congrArg (fun L : E →L[ℝ] E ↦ L v) hComp
  exact hLeft.injective

/-- Differentiate the literal translated product normal form and use
the actual product jet. This fully identifies the charted quotient
derivative on the genuine horizontal×unitary split. -/
theorem actualRowQuotientDifferential_split_chart
    (w : ActualRowSaturatedSliceWindow A d e) (p : H × N) :
    actualRowQuotientChartDifferential w
      (actualRowQuotientDifferential A ((actualRowOrbitSplit A).symm p)) =
      actualNativeRowHorizontalEquiv A p.1 := by
  let T := actualRowIdentitySliceChart w
  let C := actualRowQuotientFixedChart w
  let L := actualNativeRowHorizontalEquiv A
  let P : Z → Q := actualRowOrbitProject
  let F := L.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ H N)
  have hT0 : T 0 = A := actualRowIdentitySliceChart_center w
  have hmT : MDifferentiableAt IT IM T 0 :=
    (actualRowIdentitySliceChart_smoothAt w).mdifferentiableAt (by simp)
  have hmP : MDifferentiableAt IM IQ P (T 0) := by
    rw [hT0]
    exact (actualRowQuotientProject_smooth A).mdifferentiableAt (by simp)
  have hmC : MDifferentiableAt IQ IQ C ((P ∘ T) 0) := by
    change MDifferentiableAt IQ IQ C (P (T 0))
    rw [hT0]
    exact (contMDiffAt_of_mem_maximalAtlas (actualRowQuotientFixedChart_maximalAtlas w)
      (chart_center_source w)).mdifferentiableAt (by simp)
  have hEq : C ∘ (P ∘ T) =ᶠ[𝓝 (0 : H × N)] F := by
    filter_upwards [T.open_source.mem_nhds (actualRowIdentitySliceChart_zero_source w)] with x hx
    exact actualRowQuotientProject_translated_product w 1 x hx
  have hRaw : mfderiv IT IQ (C ∘ (P ∘ T)) 0 = F := by
    rw [mfderiv_eq_fderiv]
    exact (F.hasFDerivAt.congr_of_eventuallyEq hEq).fderiv
  have hP := mfderiv_comp (0 : H × N) hmP hmT
  rw [hT0,actualRowIdentitySliceChart_mfderiv w] at hP
  have hC := mfderiv_comp (0 : H × N) hmC (hmP.comp 0 hmT)
  change mfderiv IT IQ (C ∘ (P ∘ T)) 0 =
    (mfderiv IQ IQ C (P (T 0))).comp (mfderiv IT IQ (P ∘ T) 0) at hC
  rw [hT0,hP] at hC
  exact congrArg (fun D : H × N →L[ℝ] E ↦ D p) (hC.symm.trans hRaw)

/-- Vanishing of the true quotient differential is exactly vanishing
of the actual horizontal component of the genuine native split. -/
theorem actualRowQuotientDifferential_zero_iff_horizontal_zero
    (w : ActualRowSaturatedSliceWindow A d e) (v : M) :
    actualRowQuotientDifferential A v = 0 ↔ (actualRowOrbitSplit A v).1 = 0 := by
  have h := actualRowQuotientDifferential_split_chart w (actualRowOrbitSplit A v)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  constructor
  · intro hv
    rw [hv,map_zero] at h
    apply (actualNativeRowHorizontalEquiv A).injective
    exact h.symm.trans (map_zero _).symm
  · intro hv
    rw [hv,map_zero] at h
    apply actualRowQuotientChartDifferential_injective w
    exact h.trans (map_zero _).symm

/-- Exact equality of the native vertical tangent with the range of the
actual unitary orbit differential at its actual group identity. -/
theorem actualRowQuotientDifferential_ker_of_window (w : ActualRowSaturatedSliceWindow A d e) :
    (actualRowQuotientDifferential A).ker = (actualUnitaryOrbitDerivative A).range := by
  ext v
  change actualRowQuotientDifferential A v = 0 ↔ ∃ n : N, actualUnitaryOrbitDerivative A n = v
  rw [actualRowQuotientDifferential_zero_iff_horizontal_zero w v]
  let S := actualRowOrbitSplit A
  constructor
  · intro hz
    refine ⟨(S v).2,?_⟩
    have h : S.symm (S v) = v := S.symm_apply_apply v
    rw [actualRowOrbitSplit_symm_apply A (S v),show (S v).1 = 0 from hz,
      Submodule.coe_zero,zero_add] at h
    exact h
  · rintro ⟨n,rfl⟩
    have h : S.symm ((0 : H),n) = actualUnitaryOrbitDerivative A n := by
      rw [actualRowOrbitSplit_symm_apply A ((0 : H),n)]
      exact zero_add _
    have hp : S (actualUnitaryOrbitDerivative A n) = ((0 : H),n) := by
      rw [← h,S.apply_symm_apply]
    exact congrArg Prod.fst hp

theorem actualRowQuotientDifferential_ker (A : Z) :
    (actualRowQuotientDifferential A).ker = (actualUnitaryOrbitDerivative A).range := by
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  exact actualRowQuotientDifferential_ker_of_window w

#print axioms actualRowQuotientChartDifferential
#print axioms actualRowQuotientChartDifferential_injective
#print axioms actualRowQuotientDifferential_split_chart
#print axioms actualRowQuotientDifferential_zero_iff_horizontal_zero
#print axioms actualRowQuotientDifferential_ker_of_window
#print axioms actualRowQuotientDifferential_ker
end CannasHarness.Smooth.HW20ActualRowQuotientOrbitKernel

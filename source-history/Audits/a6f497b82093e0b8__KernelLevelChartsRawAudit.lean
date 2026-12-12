import CannasHarness.Chapter29LiteralKernelLevelChartTopology
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology ContDiff
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter29OriginalKernelLevelLocalCharts
open CannasHarness.Chapter29LiteralKernelLevelChartTopology
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace

namespace CannasHarness.KernelLevelChartsRaw.Generic
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (f : E→F) (L : E→L[ℝ]F) (a : E)
example (hf : ContDiff ℝ ∞ f) (hL : HasFDerivAt f L a) (hSurj : Function.Surjective L) :
    Nonempty (SmoothAmbientSubmersionChart f L a) :=
  exists_smooth_ambient_submersion_chart f L a hf hL hSurj
variable (C : SmoothAmbientSubmersionChart f L a)
example : ContDiffOn ℝ ∞ C.coordinates.symm C.coordinates.target := C.inverse_smooth
example : ContDiff ℝ ∞ C.coordinates := C.forward_smooth
example (v : L.ker) : C.projection v=v := C.projection_on_kernel v
example : Nonempty (zeroFiberChartSource C ≃ₜ zeroFiberChartTarget C) := ⟨zeroFiberLocalHomeomorph C⟩
example : ContDiffOn ℝ ∞ (zeroFiberParam C) (zeroFiberChartTarget C) := zeroFiberParam_smooth C
example {y : L.ker} (hy : y∈zeroFiberChartTarget C) :
    Function.Injective (fderiv ℝ (zeroFiberParam C) y) := zeroFiberParam_injective_derivative C hy
example {y : L.ker} (hy : y∈zeroFiberChartTarget C) : f (zeroFiberParam C y)=0 := zeroFiberParam_level C hy
example {x : E} (hx : x∈C.coordinates.source) :
    f x=0 ↔ ∃y∈zeroFiberChartTarget C,zeroFiberParam C y=x := zeroFiber_exact_slice C hx
example (ha : f a=0) : zeroFiberParam C 0=a := zeroFiberParam_zero C ha
example (ha : f a=0) : HasStrictFDerivAt (zeroFiberParam C) L.ker.subtypeL 0 := zeroFiberParam_center_jet C ha
end CannasHarness.KernelLevelChartsRaw.Generic

namespace CannasHarness.KernelLevelChartsRaw.Original
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
  (z : S.indices→ℂ) (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0)
local notation "C0" => actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz
example : z∈(C0).coordinates.source := (C0).center_mem
example : (C0).coordinates z=(0,0) := by
  rw [(C0).center_value,(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices z).mpr hz]
example : ContDiffOn ℝ ∞ (C0).coordinates.symm (C0).coordinates.target := (C0).inverse_smooth
example : ContDiffOn ℝ ∞ (zeroFiberParam C0) (zeroFiberChartTarget C0) := zeroFiberParam_smooth C0
example (x : S.indices→ℂ) : actualRestrictedKernelMoment Gamma normal bounds S.indices x=0 ↔
    ((C0).coordinates x).1=0 :=
  actual_ambient_chart_literal_zero_iff Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz x
example (x : S.indices→ℂ) (hx : x∈(C0).coordinates.source) :
    actualRestrictedKernelMoment Gamma normal bounds S.indices x=0 ↔
      ∃y∈zeroFiberChartTarget C0,zeroFiberParam C0 y=x :=
  actual_original_level_exact_local_slice Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz x hx
example : Nonempty (literalZeroChartSource Gamma normal bounds S.indices z C0 ≃ₜ zeroFiberChartTarget C0) :=
  ⟨literalZeroLocalHomeomorph Gamma normal bounds S.indices z C0⟩
example (y : zeroFiberChartTarget C0) :
    ((literalZeroLocalHomeomorph Gamma normal bounds S.indices z C0).symm y).val.val=zeroFiberParam C0 y.val :=
  literalZeroLocalHomeomorph_inverse_value Gamma normal bounds S.indices z C0 y
example : (⟨z,hz⟩ : {x : S.indices→ℂ // actualRestrictedKernelMoment Gamma normal bounds S.indices x=0})∈
    literalZeroChartSource Gamma normal bounds S.indices z C0 :=
  literalZero_center_mem Gamma normal bounds S.indices z C0 hz
include h0 hCompact hCharts in
example [Fintype I] (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀w : S0.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S0.indices w=0→
      Nonempty (SmoothAmbientSubmersionChart (actualContinuousKernelMoment Gamma normal bounds S0.indices)
        (actualKernelMomentDifferential Gamma normal S0.indices w) w) :=
  actual_raw_original_zero_level_local_charts Gamma normal Z0 R0 h0 bounds P hCompact hCharts hP hPrimitive
end CannasHarness.KernelLevelChartsRaw.Original

namespace CannasHarness.KernelLevelChartsRaw.CircleCalibration
/-- Actual nonlinear circle level at a pole with one coordinate zero.
No local chart, complement, inverse or regularity witness is assumed. -/
def circleEquation (x : ℝ×ℝ) : ℝ := x.1*x.1+x.2*x.2-1
def poleDifferential : (ℝ×ℝ)→L[ℝ]ℝ := (2 : ℝ)•ContinuousLinearMap.fst ℝ ℝ ℝ
theorem circle_smooth : ContDiff ℝ ∞ circleEquation := by
  exact ((contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)).sub contDiff_const
theorem circle_pole_derivative : HasFDerivAt circleEquation poleDifferential (1,0) := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((1,0) : ℝ×ℝ))).mul (hasFDerivAt_fst (𝕜 := ℝ) (p := ((1,0) : ℝ×ℝ)))).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((1,0) : ℝ×ℝ))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := ((1,0) : ℝ×ℝ))))).sub_const (1 : ℝ)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro x
  simp [poleDifferential]
  ring
theorem pole_surjective : Function.Surjective poleDifferential := by
  intro r
  refine ⟨(r/2,0),?_⟩
  change 2*(r/2)=r
  ring
def poleChart : SmoothAmbientSubmersionChart circleEquation poleDifferential (1,0) :=
  smoothAmbientSubmersionChart circleEquation poleDifferential (1,0) circle_smooth circle_pole_derivative pole_surjective
example : Nonempty (zeroFiberChartSource poleChart ≃ₜ zeroFiberChartTarget poleChart) := ⟨zeroFiberLocalHomeomorph poleChart⟩
example : zeroFiberParam poleChart 0=(1,0) := zeroFiberParam_zero poleChart (by norm_num [circleEquation])
example (x : ℝ×ℝ) (hx : x∈poleChart.coordinates.source) :
    x.1*x.1+x.2*x.2=1 ↔ ∃y∈zeroFiberChartTarget poleChart,zeroFiberParam poleChart y=x := by
  have h := zeroFiber_exact_slice poleChart hx
  change (x.1*x.1+x.2*x.2-1=0 ↔ _) at h
  simpa only [sub_eq_zero] using h
example {y : poleDifferential.ker} (hy : y∈zeroFiberChartTarget poleChart) :
    Function.Injective (fderiv ℝ (zeroFiberParam poleChart) y) := zeroFiberParam_injective_derivative poleChart hy
end CannasHarness.KernelLevelChartsRaw.CircleCalibration

#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberChartSource
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberChartTarget
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_level
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_source
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_coordinates
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiber_source_target
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberLocalHomeomorph
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_smooth
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiber_forward_ambient_smooth
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiber_chart_center_mem
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiber_target_zero_mem
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_zero
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_center_jet
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_injective_derivative
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiberParam_center_injective_derivative
#print axioms CannasHarness.Chapter29ActualZeroFiberSliceChart.zeroFiber_exact_slice
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroFiberHomeomorph
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroChartSource
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroPatchHomeomorph
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroLocalHomeomorph
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroLocalHomeomorph_value
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroLocalHomeomorph_inverse_value
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZeroParam_level
#print axioms CannasHarness.Chapter29LiteralKernelLevelChartTopology.literalZero_center_mem
#print axioms CannasHarness.Chapter29OriginalKernelLevelLocalCharts.actualKernelLevelAmbientChart
#print axioms CannasHarness.Chapter29OriginalKernelLevelLocalCharts.actual_ambient_chart_literal_zero_iff
#print axioms CannasHarness.Chapter29OriginalKernelLevelLocalCharts.actual_original_level_exact_local_slice
#print axioms CannasHarness.Chapter29OriginalKernelLevelLocalCharts.actual_raw_original_zero_level_local_charts
#print axioms CannasHarness.Chapter29SmoothAmbientSubmersionChart.SmoothAmbientSubmersionChart
#print axioms CannasHarness.Chapter29SmoothAmbientSubmersionChart.exists_smooth_ambient_submersion_chart
#print axioms CannasHarness.Chapter29SmoothAmbientSubmersionChart.smoothAmbientSubmersionChart
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.circleEquation
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.poleDifferential
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.circle_smooth
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.circle_pole_derivative
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.pole_surjective
#print axioms CannasHarness.KernelLevelChartsRaw.CircleCalibration.poleChart

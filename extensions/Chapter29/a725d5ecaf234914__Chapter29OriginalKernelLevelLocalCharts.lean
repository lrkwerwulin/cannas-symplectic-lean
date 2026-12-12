import CannasHarness.Chapter29ActualZeroFiberSliceChart
import CannasHarness.Chapter29ActualKernelMomentRegularValue

/-! Actual ambient IFT coordinates and both directions of the ORIGINAL
literal kernel-moment zero-fiber slice. Surjectivity is derived from
original finite-H/period/cone data, never supplied as a hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff
namespace CannasHarness.Chapter29OriginalKernelLevelLocalCharts
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29ActualKernelMomentRegularValue
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] (Gamma : AddSubgroup D) (normal : I→Gamma)
  {m n : ℕ} (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D)
  (h0 : ∀i,(Z0 i).val=R0 i) (bounds : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))

/-- Exact smooth ambient normal coordinates at every ORIGINAL zero
point, with a constructed actual projection onto ker(d nu_z). -/
def actualKernelLevelAmbientChart (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) :
    SmoothAmbientSubmersionChart (actualContinuousKernelMoment Gamma normal bounds S.indices)
      (actualKernelMomentDifferential Gamma normal S.indices z) z := by
  have hSurj := actual_original_zero_level_fderiv_surjective Gamma normal Z0 R0 h0 bounds P S
    hCompact hPrim hCharts z hz
  rw [actualKernelMoment_fderiv] at hSurj
  exact smoothAmbientSubmersionChart _ _ z
    (actualKernelMoment_contDiff Gamma normal bounds S.indices)
    (actualKernelMoment_hasFDerivAt Gamma normal bounds S.indices z) hSurj

/-- Literal algebraic zero iff the constructed ambient coordinate's
first component vanishes. This identity holds even off chart source. -/
theorem actual_ambient_chart_literal_zero_iff (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) (x : S.indices→ℂ) :
    actualRestrictedKernelMoment Gamma normal bounds S.indices x=0 ↔
      ((actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz).coordinates x).1=0 := by
  rw [(actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz).coordinates_value]
  exact (actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm

/-- Every nearby original zero point comes from a genuine admissible
kernel parameter, and every such parameter lies in the original zero
fiber. This is local, not a global parameterization of the compact set. -/
theorem actual_original_level_exact_local_slice (z : S.indices→ℂ)
    (hz : actualRestrictedKernelMoment Gamma normal bounds S.indices z=0) (x : S.indices→ℂ)
    (hx : x∈(actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz).coordinates.source) :
    actualRestrictedKernelMoment Gamma normal bounds S.indices x=0 ↔
      ∃y∈zeroFiberChartTarget
        (actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz),
        zeroFiberParam (actualKernelLevelAmbientChart Gamma normal Z0 R0 h0 bounds P S hCompact hPrim hCharts z hz) y=x := by
  rw [← actualContinuousKernelMoment_zero_iff]
  exact zeroFiber_exact_slice _ hx

include h0 hCompact hCharts in
/-- Raw original finite-H entry: selection, active basis, actual onto
native derivative and local smooth coordinates are all constructed.
No selected-list/regular-value/chart/implicit-function witness input. -/
theorem actual_raw_original_zero_level_local_charts [Fintype I]
    (hP : P={x | ∀i,x (normal i).val≤bounds i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
    ∀z : S0.indices→ℂ,actualRestrictedKernelMoment Gamma normal bounds S0.indices z=0→
      Nonempty (SmoothAmbientSubmersionChart
        (actualContinuousKernelMoment Gamma normal bounds S0.indices)
        (actualKernelMomentDifferential Gamma normal S0.indices z) z) := by
  let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P hP
  dsimp only
  intro z hz
  have hSurj := actual_raw_finite_halfspace_zero_regular Gamma normal Z0 R0 h0 bounds P hCompact
    hCharts hP hPrimitive z hz
  rw [actualKernelMoment_fderiv] at hSurj
  exact exists_smooth_ambient_submersion_chart _ _ z
    (actualKernelMoment_contDiff Gamma normal bounds S0.indices)
    (actualKernelMoment_hasFDerivAt Gamma normal bounds S0.indices z) hSurj

end CannasHarness.Chapter29OriginalKernelLevelLocalCharts

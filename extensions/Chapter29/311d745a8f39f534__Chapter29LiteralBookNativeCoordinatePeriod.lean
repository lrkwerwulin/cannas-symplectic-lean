import CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookDiscretePeriodKernel
open CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
open CannasHarness.Chapter29LiteralBookAdditiveCubeCharts
open CannasHarness.Chapter29LiteralBookAdditiveCubeTransitions
open CannasHarness.Chapter29LiteralBookAdditiveNativeAtlas

variable {K F : Type} [Fintype K]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "c" => literalBookAdditiveNativeCenter normal bound rows q

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Module.Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "E" => (J → ℝ)
local notation "IE" => modelWithCornersSelf ℝ E
local notation "EH" => literalBookRealQuotientComplementContinuousEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "Chart" => literalBookAdditiveCubeChart normal bound rows q B idx hIdx hRow hActive hCover
local notation "T" => literalBookAdditiveCubeChange normal bound rows q B idx hIdx hRow hActive hCover
local notation "Atlas" => literalBookAdditiveNativeChartedSpace normal bound rows q B idx hIdx hRow hActive hCover

/-- The literal original period map in its original real complement
coordinates, not an adjustable map to a separate model torus. -/
def literalBookNativeCoordinatePeriod : E →+ Qt :=
  (ρ).comp (EH).symm.toLinearEquiv.toLinearMap.toAddMonoidHom

local notation "π" => literalBookNativeCoordinatePeriod normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookNativeCoordinatePeriod_apply (v : E) : π v = ρ ((EH).symm v) := rfl

theorem literalBookNativeCoordinatePeriod_on_original (x : Qr) : π (EH x) = ρ x := by
  change ρ ((EH).symm (EH x)) = ρ x
  rw [(EH).symm_apply_apply]

theorem literalBookNativeCoordinatePeriod_continuous : Continuous (π : E → Qt) :=
  (literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q).continuous.comp (EH).symm.continuous

theorem literalBookNativeCoordinatePeriod_value_mem_chart_target (v : E) :
    v ∈ (Chart ((EH).symm v)).target := by
  rw [literalBookAdditiveCubeChart_target]
  simpa only [(EH).apply_symm_apply] using
    literalBookNativeCubeBox_center normal bound rows q B idx hIdx hRow hActive hCover ((EH).symm v)

theorem literalBookNativeCoordinatePeriod_eq_chart_symm (a : Qr) {w : E} (hw : w ∈ (Chart a).target) :
    π w = (Chart a).symm w := by
  rw [literalBookAdditiveCubeChart_target] at hw
  exact (literalBookAdditiveCubeChart_symm_apply normal bound rows q B idx hIdx hRow hActive hCover a ⟨w,hw⟩).symm

/-- Each original point is in an actual box on which periodization
literally equals the already verified smooth inverse chart. -/
theorem literalBookNativeCoordinatePeriod_contMDiff :
    letI := Atlas
    ContMDiff IE IE ∞ (π : E → Qt) := by
  letI := Atlas
  letI := literalBookAdditiveNative_isManifold normal bound rows q B idx hIdx hRow hActive hCover
  intro v
  let a := (EH).symm v
  have hv : v ∈ (Chart a).target :=
    literalBookNativeCoordinatePeriod_value_mem_chart_target normal bound rows q B idx hIdx hRow hActive hCover v
  have h : ContMDiffOn IE IE ∞ (π : E → Qt) (Chart a).target :=
    (literalBookAdditiveCubeChart_symm_contMDiffOn normal bound rows q B idx hIdx hRow hActive hCover a).congr
      (fun _ hw => literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hIdx hRow hActive hCover a hw)
  exact (h v hv).contMDiffAt ((Chart a).open_target.mem_nhds hv)

/-- It is the actual chosen native chart at the image point that
gives the local transition with derivative id, not a substitute
chart chosen just for this derivative assertion. -/
theorem literalBookNativeCoordinatePeriod_chartAt_hasFDerivAt (v : E) :
    letI := Atlas
    HasFDerivAt ((chartAt E (π v)) ∘ (π : E → Qt)) (ContinuousLinearMap.id ℝ E) v := by
  letI := Atlas
  let a := (EH).symm v
  let b := c (π v)
  have hv : v ∈ (Chart a).target :=
    literalBookNativeCoordinatePeriod_value_mem_chart_target normal bound rows q B idx hIdx hRow hActive hCover v
  have he : (Chart a).symm v = π v :=
    (literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hIdx hRow hActive hCover a hv).symm
  have hsource : v ∈ (T a b).source := by
    rw [literalBookAdditiveCubeChange,OpenPartialHomeomorph.trans_source]
    refine ⟨hv,?_⟩
    change (Chart a).symm v ∈ (Chart b).source
    rw [he]
    exact literalBookAdditiveNativeCenter_mem normal bound rows q B idx hIdx hRow hActive hCover (π v)
  have h := literalBookAdditiveCubeChange_hasFDerivAt normal bound rows q B idx hIdx hRow hActive hCover a b hsource
  have hn : ∀ᶠ w in 𝓝 v, w ∈ (Chart a).target := (Chart a).open_target.mem_nhds hv
  apply h.congr_of_eventuallyEq
  filter_upwards [hn] with w hw
  change Chart b (π w) = Chart b ((Chart a).symm w)
  rw [literalBookNativeCoordinatePeriod_eq_chart_symm normal bound rows q B idx hIdx hRow hActive hCover a hw]

set_option backward.isDefEq.respectTransparency false in
theorem literalBookNativeCoordinatePeriod_hasMFDerivAt (v : E) :
    letI := Atlas
    HasMFDerivAt IE IE (π : E → Qt) v (ContinuousLinearMap.id ℝ E) := by
  letI := Atlas
  refine ⟨(literalBookNativeCoordinatePeriod_continuous normal bound rows q B idx hIdx hRow hActive hCover).continuousAt,?_⟩
  have h := literalBookNativeCoordinatePeriod_chartAt_hasFDerivAt normal bound rows q B idx hIdx hRow hActive hCover v
  have hw : writtenInExtChartAt IE IE v (π : E → Qt) = ((chartAt E (π v)) ∘ (π : E → Qt)) := by
    rw [writtenInExtChartAt,extChartAt_model_space_eq_id,extChartAt_coe]
    rfl
  have hx : extChartAt IE v v = v := rfl
  have hr : range IE = (univ : Set E) := range_id
  rw [hw,hx,hr,hasFDerivWithinAt_univ]
  change HasFDerivAt ((chartAt E (π v)) ∘ (π : E → Qt)) (ContinuousLinearMap.id ℝ E) v
  exact h

theorem literalBookNativeCoordinatePeriod_mfderiv (v : E) :
    letI := Atlas
    mfderiv IE IE (π : E → Qt) v = ContinuousLinearMap.id ℝ E := by
  letI := Atlas
  exact (literalBookNativeCoordinatePeriod_hasMFDerivAt normal bound rows q B idx hIdx hRow hActive hCover v).mfderiv

#print axioms literalBookNativeCoordinatePeriod_apply
#print axioms literalBookNativeCoordinatePeriod_on_original
#print axioms literalBookNativeCoordinatePeriod_continuous
#print axioms literalBookNativeCoordinatePeriod_eq_chart_symm
#print axioms literalBookNativeCoordinatePeriod_contMDiff
#print axioms literalBookNativeCoordinatePeriod_chartAt_hasFDerivAt
#print axioms literalBookNativeCoordinatePeriod_hasMFDerivAt
#print axioms literalBookNativeCoordinatePeriod_mfderiv
end CannasHarness.Chapter29LiteralBookNativeCoordinatePeriod

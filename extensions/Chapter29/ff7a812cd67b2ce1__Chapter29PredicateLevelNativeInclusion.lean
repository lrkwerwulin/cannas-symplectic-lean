import CannasHarness.Chapter29PredicateLevelGlobalAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-! Native smooth inclusion and actual mfderiv for the SAME constructed
fixed-model global atlas. No new or incompatible charted space. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29PredicateLevelNativeInclusion
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29ActualZeroFiberSliceChart
open CannasHarness.Chapter29FixedPredicateLevelCharts
open CannasHarness.Chapter29PredicateLevelGlobalAtlas
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop} (hp : ∀x,p x↔f x=0)
  (L : {x : E // p x}→(E→L[ℝ]F))
  (C : ∀z : {x : E // p x},SmoothAmbientSubmersionChart f (L z) z.val)
  (A : ∀z : {x : E // p x},(L z).ker≃L[ℝ]H)

/-- Preferred extended chart of the PREVIOUS exact atlas is centered. -/
theorem predicateLevel_extChart_center (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    extChartAt 𝓘(ℝ,H) z z=0 := by
  letI := predicateLevelChartedSpace hp L C A
  change fixedPredicateLevelChart (C z) (A z) hp z.property z=0
  exact fixedPredicateLevelChart_center_value (C z) (A z) hp z.property

/-- Actual chart expression of literal inclusion agrees locally with
its actual ambient slice, using the unchanged atlas and true target. -/
theorem predicateInclusion_written_eventuallyEq (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    writtenInExtChartAt 𝓘(ℝ,H) 𝓘(ℝ,E) z (Subtype.val : {x : E // p x}→E)=ᶠ[𝓝 0]
      (fun y : H ↦ zeroFiberParam (C z) ((A z).symm y)) := by
  letI := predicateLevelChartedSpace hp L C A
  let e := fixedPredicateLevelChart (C z) (A z) hp z.property
  have h0 : (0 : H)∈e.target := by
    have h := e.map_source (fixedPredicateLevelChart_center_mem (C z) (A z) hp z.property)
    rw [fixedPredicateLevelChart_center_value] at h
    exact h
  filter_upwards [e.open_target.mem_nhds h0] with y hy
  change ((fixedPredicateLevelChart (C z) (A z) hp z.property).symm y).val=_
  exact fixedPredicateLevelChart_inverse_value (C z) (A z) hp z.property hy

/-- Full native C-infinity smoothness of the ORIGINAL subtype inclusion. -/
theorem predicateLevelInclusion_contMDiff :
    letI := predicateLevelChartedSpace hp L C A
    ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ (Subtype.val : {x : E // p x}→E) := by
  letI := predicateLevelChartedSpace hp L C A
  intro z
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hParam : ContDiffAt ℝ ∞ (fun y : H ↦ zeroFiberParam (C z) ((A z).symm y)) 0 := by
    have ho : ContDiffAt ℝ ∞ (zeroFiberParam (C z)) ((A z).symm (0 : H)) := by
      rw [map_zero]
      exact (zeroFiberParam_smooth (C z)).contDiffAt
        ((zeroFiberChartTarget (C z)).isOpen.mem_nhds
          (zeroFiber_target_zero_mem (C z) ((hp z.val).mp z.property)))
    exact ho.comp 0 (A z).symm.contDiff.contDiffAt
  have hWritten := hParam.congr_of_eventuallyEq
    (predicateInclusion_written_eventuallyEq hp L C A z)
  simpa only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id,predicateLevel_extChart_center hp L C A z] using hWritten.contDiffWithinAt (s := univ)

/-- Actual manifold derivative, proved from the native slice jet in
this SAME global atlas, not supplied as a derivative witness. -/
theorem predicateLevelInclusion_hasMFDerivAt (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    HasMFDerivAt 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z
      ((L z).ker.subtypeL.comp (A z).symm.toContinuousLinearMap) := by
  letI := predicateLevelChartedSpace hp L C A
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hParam : HasFDerivAt (fun y : H ↦ zeroFiberParam (C z) ((A z).symm y))
      ((L z).ker.subtypeL.comp (A z).symm.toContinuousLinearMap) 0 := by
    have ho : HasFDerivAt (zeroFiberParam (C z)) (L z).ker.subtypeL ((A z).symm (0 : H)) := by
      rw [map_zero]
      exact (zeroFiberParam_center_jet (C z) ((hp z.val).mp z.property)).hasFDerivAt
    exact ho.comp 0 (A z).symm.hasFDerivAt
  have hWritten := hParam.congr_of_eventuallyEq
    (predicateInclusion_written_eventuallyEq hp L C A z)
  simpa only [writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id,predicateLevel_extChart_center hp L C A z] using hWritten.hasFDerivWithinAt (s := univ)

theorem predicateLevelInclusion_mfderiv (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z=
      (L z).ker.subtypeL.comp (A z).symm.toContinuousLinearMap := by
  letI := predicateLevelChartedSpace hp L C A
  exact (predicateLevelInclusion_hasMFDerivAt hp L C A z).mfderiv

/-- Genuine tangent-space equivalence for the exact old global atlas. -/
def predicateLevelTangentKernelEquiv (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    TangentSpace 𝓘(ℝ,H) z≃L[ℝ](L z).ker := by
  letI := predicateLevelChartedSpace hp L C A
  exact (A z).symm

/-- Its composition with actual kernel inclusion is EXACTLY actual
native mfderiv of the original inclusion. -/
theorem predicateLevelTangentKernelEquiv_comp_inclusion (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    (L z).ker.subtypeL.comp (predicateLevelTangentKernelEquiv hp L C A z).toContinuousLinearMap=
      mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z := by
  letI := predicateLevelChartedSpace hp L C A
  exact (predicateLevelInclusion_mfderiv hp L C A z).symm

theorem predicateLevelInclusion_mfderiv_range (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z).range=(L z).ker := by
  letI := predicateLevelChartedSpace hp L C A
  rw [predicateLevelInclusion_mfderiv]
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact ((A z).symm v).property
  · intro hu
    refine ⟨A z ⟨u,hu⟩,?_⟩
    change (((A z).symm ((A z) ⟨u,hu⟩)) : E)=u
    rw [(A z).symm_apply_apply]

theorem predicateLevelInclusion_mfderiv_injective (z : {x : E // p x}) :
    letI := predicateLevelChartedSpace hp L C A
    Function.Injective (mfderiv 𝓘(ℝ,H) 𝓘(ℝ,E) (Subtype.val : {x : E // p x}→E) z) := by
  letI := predicateLevelChartedSpace hp L C A
  rw [predicateLevelInclusion_mfderiv]
  intro u v huv
  apply (A z).symm.injective
  exact Subtype.ext huv

end CannasHarness.Chapter29PredicateLevelNativeInclusion

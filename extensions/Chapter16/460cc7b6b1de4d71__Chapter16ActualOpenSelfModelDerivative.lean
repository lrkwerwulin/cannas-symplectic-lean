import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Restricting a differentiable map to a genuine stock Opens subtype:
the two written coordinate maps agree as germs of the same chosen
charts, so the actual derivative is unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Function Filter ChartedSpace TopologicalSpace
open scoped Manifold Topology
namespace CannasHarness.Ch16ActualOpenSelfModelDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]

local notation "I" => 𝓘(𝕜,E)
local notation "J" => 𝓘(𝕜,F)

theorem selfModel_opens_writtenInExtChartAt_eventuallyEq (U : Opens M) (f : M → N) (x : U) :
    (writtenInExtChartAt I J x (fun y : U => f y.val) : E → F) =ᶠ[𝓝 (chartAt E x.val x.val)]
      (writtenInExtChartAt I J x.val f : E → F) := by
  unfold writtenInExtChartAt
  simp only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    id_comp,comp_id]
  filter_upwards [U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)] with z hz
  exact congrArg (fun q : M => chartAt F (f x.val) (f q)) hz.symm

theorem selfModel_opens_hasMFDerivAt_restrict (U : Opens M) {f : M → N} (x : U)
    {D : E →L[𝕜] F} (h : HasMFDerivAt I J f x.val D) :
    HasMFDerivAt I J (fun y : U => f y.val) x D := by
  have hOld := h.2
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ] at hOld
  change HasFDerivAt (writtenInExtChartAt I J x.val f) D (chartAt E x.val x.val) at hOld
  refine ⟨h.1.comp continuous_subtype_val.continuousAt,?_⟩
  rw [ModelWithCorners.range_eq_univ,hasFDerivWithinAt_univ]
  change HasFDerivAt (writtenInExtChartAt I J x (fun y : U => f y.val)) D (chartAt E x.val x.val)
  exact hOld.congr_of_eventuallyEq (selfModel_opens_writtenInExtChartAt_eventuallyEq U f x)

theorem selfModel_opens_mfderiv_restrict (U : Opens M) {f : M → N} (x : U)
    (h : MDifferentiableAt I J f x.val) :
    (mfderiv I J (fun y : U => f y.val) x : E →L[𝕜] F) = mfderiv I J f x.val :=
  (selfModel_opens_hasMFDerivAt_restrict U x h.hasMFDerivAt).mfderiv

#print axioms selfModel_opens_writtenInExtChartAt_eventuallyEq
#print axioms selfModel_opens_hasMFDerivAt_restrict
#print axioms selfModel_opens_mfderiv_restrict
end CannasHarness.Ch16ActualOpenSelfModelDerivative

import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology TopologicalSpace Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeCenteredInverseJet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The actual open-subtype inclusion into a vector space has the
identity native jet in its *inherited* manifold atlas. -/
theorem actualNativeOpenVectorSubtype_hasMFDerivAt (U:Opens E) (x:U) :
    HasMFDerivAt Iₘ Iₘ (Subtype.val:U→E) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  have hx : extChartAt Iₘ x x=x.val := rfl
  rw [hx]
  have h := Opens.chartAt_subtype_val_symm_eventuallyEq (H:=E) U (x:=x)
  have he : writtenInExtChartAt Iₘ Iₘ x (Subtype.val:U→E)=ᶠ[𝓝 x.val] id := by
    have hComp : writtenInExtChartAt Iₘ Iₘ x (Subtype.val:U→E)=
        Subtype.val ∘ (chartAt E x).symm := rfl
    change (id:E→E)=ᶠ[𝓝 x.val] Subtype.val ∘ (chartAt E x).symm at h
    rw [hComp]
    exact h.symm
  have hr : range Iₘ=(univ:Set E) := range_id
  rw [hr,hasFDerivWithinAt_univ]
  exact (hasFDerivAt_id x.val).congr_of_eventuallyEq he

variable {M:Type} [TopologicalSpace M] [ChartedSpace E M]

/-- The inverse of an actual native smooth open chart with identity
first jet also has identity first jet at its literal image. The
calculation is made with the true left inverse near the basepoint. -/
theorem actualNativeCenteredPartialInverse_hasMFDerivAt
    (C:PartialDiffeomorph Iₘ Iₘ M E ∞) {p:M} (hp:p∈C.source)
    (hD:HasMFDerivAt Iₘ Iₘ C p (ContinuousLinearMap.id ℝ E)) :
    HasMFDerivAt Iₘ Iₘ C.symm (C p) (ContinuousLinearMap.id ℝ E) := by
  have hpT : C p∈C.symm.source := C.map_source hp
  let B : E→L[ℝ]E := mfderiv Iₘ Iₘ C.symm (C p)
  have hS : HasMFDerivAt Iₘ Iₘ C.symm (C p) B :=
    (C.symm.mdifferentiableAt (by simp) hpT).hasMFDerivAt
  have he : (@id M)=ᶠ[𝓝 p] (C.symm : E→M)∘(C:M→E) :=
    Filter.eventuallyEq_of_mem (C.open_source.mem_nhds hp) (fun _ hq↦(C.left_inv hq).symm)
  have h := (hS.comp p hD).congr_of_eventuallyEq he
  have hEq : (ContinuousLinearMap.id ℝ E) = B.comp (ContinuousLinearMap.id ℝ E) := by
    calc
      (ContinuousLinearMap.id ℝ E) = mfderiv Iₘ Iₘ (@id M) p := mfderiv_id.symm
      _ = B.comp (ContinuousLinearMap.id ℝ E) := h.mfderiv
  exact hS.congr_mfderiv ((ContinuousLinearMap.comp_id B).symm.trans hEq.symm)

#print axioms actualNativeOpenVectorSubtype_hasMFDerivAt
#print axioms actualNativeCenteredPartialInverse_hasMFDerivAt
end CannasHarness.Chapter28ActualNativeCenteredInverseJet

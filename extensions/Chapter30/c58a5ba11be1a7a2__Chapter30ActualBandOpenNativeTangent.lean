import CannasHarness.Chapter30ActualBandLiteralPairSmoothUniversal

/-! Exact tangent bookkeeping in the already available
native self-model charts. No new local-diffeomorphism API
or larger historical replay is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology Filter TopologicalSpace
open scoped ContDiff Manifold

section OpenSelfModel
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X]
local notation "IX" => 𝓘(ℝ,E)

/-- The derivative of the literal open subtype inclusion in
the unchanged charted manifold is the identity in its
native model. Compare actual restricted charts with the
ambient identity near the specified chart point. -/
theorem book_hasMFDerivAt_native_open_subtype_val (S : Opens X) (z : S) :
    HasMFDerivAt IX IX (Subtype.val : S → X) z (ContinuousLinearMap.id ℝ E) := by
  have h := S.chartAt_subtype_val_symm_eventuallyEq (H:=E) (x:=z)
  have he : writtenInExtChartAt IX IX z (Subtype.val : S → X) =ᶠ[𝓝 (extChartAt IX z z)]
      writtenInExtChartAt IX IX z.val (id : X → X) := by
    change (fun v : E => chartAt E z.val (((chartAt E z).symm v).val)) =ᶠ[𝓝 (chartAt E z.val z.val)]
      (fun v : E => chartAt E z.val ((chartAt E z.val).symm v))
    exact h.symm.mono (fun _ hv => congrArg (fun x : X => chartAt E z.val x) hv)
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  exact ((hasMFDerivAt_id (I:=IX) z.val).2).congr_of_eventuallyEq
    (he.filter_mono nhdsWithin_le_nhds) he.eq_of_nhds

end OpenSelfModel

section NativeTwoSided
variable {E F H K X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Z] [ChartedSpace K Z]
variable {IX : ModelWithCorners ℝ E H} {IZ : ModelWithCorners ℝ F K}

/-- Differentiate the two actual inverse equations of one
native diffeomorphism, retaining both exact basepoints. -/
theorem book_native_mfderiv_two_sided_inverse
    (e : Diffeomorph IX IZ X Z ∞) (x : X) :
    (mfderiv IZ IX e.symm (e x) : F →L[ℝ] E).comp (mfderiv IX IZ e x) = ContinuousLinearMap.id ℝ E ∧
      (mfderiv IX IZ e x : E →L[ℝ] F).comp (mfderiv IZ IX e.symm (e x)) = ContinuousLinearMap.id ℝ F := by
  have he : MDifferentiable IX IZ e := e.contMDiff.mdifferentiable (by simp)
  have hS : MDifferentiable IZ IX e.symm := e.symm.contMDiff.mdifferentiable (by simp)
  have h₁ : (fun z : X => e.symm (e z)) = id := funext e.symm_apply_apply
  have h₂ : (fun z : Z => e (e.symm z)) = id := funext e.apply_symm_apply
  have hd₁ := mfderiv_comp (I:=IX) (I':=IZ) (I'':=IX) (f:=e) (g:=e.symm) x (hS (e x)) (he x)
  have hd₂ := mfderiv_comp (I:=IZ) (I':=IX) (I'':=IZ) (f:=e.symm) (g:=e) (e x)
    (he (e.symm (e x))) (hS (e x))
  change (mfderiv IX IX (fun z : X => e.symm (e z)) x : E→L[ℝ]E) =
    (mfderiv IZ IX e.symm (e x)).comp (mfderiv IX IZ e x) at hd₁
  change (mfderiv IZ IZ (fun z : Z => e (e.symm z)) (e x) : F→L[ℝ]F) =
    (mfderiv IX IZ e (e.symm (e x))).comp (mfderiv IZ IX e.symm (e x)) at hd₂
  rw [h₁,mfderiv_id] at hd₁
  rw [h₂,mfderiv_id,e.symm_apply_apply] at hd₂
  exact ⟨hd₁.symm,hd₂.symm⟩

end NativeTwoSided
end Cannas.ActualBookNearbyFree

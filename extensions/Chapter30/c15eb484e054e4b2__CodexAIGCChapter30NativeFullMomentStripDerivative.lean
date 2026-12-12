import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
noncomputable section
open Set Function Filter TopologicalSpace
open scoped Topology ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeMoser

section OpenIdentity
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]
local notation "IE" => 𝓘(ℝ,E)

private theorem nativeSelfChart_inverse_center_derivative [IsManifold IE 1 X] (x : X) :
    (mfderiv IE IE (chartAt E x).symm (chartAt E x x) : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  have h := mfderivWithin_range_extChartAt_symm (I := IE) (x := x)
  have hv := congrArg (fun L : E →L[ℝ] E => L v) h
  change (mfderiv IE IE (chartAt E x).symm (chartAt E x x) : E →L[ℝ] E) v = v
  simpa only [extChartAt_coe,extChartAt_coe_symm,modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,Function.comp_id,Function.id_comp,range_id,
    mfderivWithin_univ,ContinuousLinearMap.id_apply] using! hv

theorem nativeOpenSubtype_mfderiv_identity [IsManifold IE ∞ X] (U : Opens X) (x : ↥U) :
    (mfderiv IE IE (Subtype.val : ↥U → X) x : E →L[ℝ] E) =
      ContinuousLinearMap.id ℝ E := by
  let c := chartAt E x.val
  let e := chartAt E x
  let j : ↥U → X := Subtype.val
  let y := e x
  have hcc : y = c x.val := rfl
  have hE : e = c.subtypeRestr ⟨x⟩ := rfl
  have hy : y ∈ e.target := e.map_source (mem_chart_source E x)
  have hx : e.symm y = x := e.left_inv (mem_chart_source E x)
  have hNear : j ∘ e.symm =ᶠ[𝓝 y] c.symm := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    change Subtype.val ((c.subtypeRestr ⟨x⟩).symm z) = c.symm z
    exact c.subtypeRestr_symm_apply ⟨x⟩ (hE ▸ hz)
  have hf : MDifferentiableAt IE IE j x :=
    ((contMDiff_subtype_val (U := U) (I := IE) (n := ∞)) x).mdifferentiableAt (by simp)
  have hi : MDifferentiableAt IE IE e.symm y :=
    ((contMDiffOn_chart_symm (I := IE) (n := ∞) (x := x)).contMDiffAt
      (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have ho := mfderiv_comp_of_eq hf hi hx
  rw [hx] at ho
  have hF : (mfderiv IE IE (j ∘ e.symm) y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    hNear.mfderiv_eq.trans (hcc.symm ▸ nativeSelfChart_inverse_center_derivative x.val)
  have hiD : (mfderiv IE IE e.symm y : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    nativeSelfChart_inverse_center_derivative x
  have hO : ContinuousLinearMap.id ℝ E =
      (mfderiv IE IE j x : E →L[ℝ] E).comp (ContinuousLinearMap.id ℝ E) := hF.symm.trans
    (ho.trans (congrArg (fun d : E →L[ℝ] E =>
      (mfderiv IE IE j x : E →L[ℝ] E).comp d) hiD))
  exact (hO.trans (ContinuousLinearMap.comp_id _)).symm

end OpenIdentity

end CannasHarness.Smooth.Ch30NativeMoser
#print axioms CannasHarness.Smooth.Ch30NativeMoser.nativeOpenSubtype_mfderiv_identity

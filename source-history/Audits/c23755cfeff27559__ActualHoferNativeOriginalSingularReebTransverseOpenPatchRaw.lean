import CannasHarness.Chapter11HoferNativeSingularDiskReebTransversePatch

/-! Begin with the literal native characteristic equality at the
original filling point. Check the open patch in true disk coordinates
and quantify the gap using the actual extended target chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1350000
noncomputable section
open Set Filter Function Manifold Metric
open scoped ContDiff Topology Manifold
open CannasHarness.Smooth Ch11HoferEnergy Ch11HoferNativeBoundary
namespace ActualHoferNativeOriginalSingularReebTransverseOpenPatchRaw
local notation "P" => ℝ×ℝ
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem genuine_immersed_characteristic_singularity_has_transverse_actual_disk_patch
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (ι : P→M) {V : Set P} (hV : IsOpen V) (hι : ContMDiffOn IP IE ∞ ι V)
    (p : P) (hp : p∈V) (hImm : Injective (mfderiv IP IE ι p))
    (hSing : ∀ v : E,(∃ w : P,mfderiv IP IE ι p w=v) ↔ Form.eval₁ α (ι p) v=0) :
    let χ := extChartAt IE (ι p)
    ∃ ε c : ℝ,0<ε ∧ 0<c ∧ ball p ε⊆V ∧
      ∀ x∈ball p ε,ι x∈χ.source ∧ Injective (mfderiv IP IE ι x) ∧ ∀ w : P,
        mfderiv IP IE ι x w≠(show E from R.atPoint (ι x)) ∧
        c≤‖(show E from mfderiv IE IE (χ : M→E) (ι x) (R.atPoint (ι x)))-
          fderiv ℝ (fun y=>χ (ι y)) x w‖ := by
  let χ := extChartAt IE (ι p)
  have hS : (mfderiv IP IE ι p).toLinearMap.range=
      (nativeHoferContactCovector α (ι p)).toLinearMap.ker := by
    ext v
    rw [LinearMap.mem_ker]
    change (∃ w : P,mfderiv IP IE ι p w=v) ↔ nativeHoferContactCovector α (ι p) v=0
    rw [native_hofer_contact_covector_apply]
    exact hSing v
  obtain ⟨ε,c,hε,hc,hB,hAll⟩ := actual_native_hofer_original_singular_disk_reeb_transverse_open_ball
    α R hR ι hV hι p hp hImm hS
  refine ⟨ε,c,hε,hc,hB,?_⟩
  intro x hx
  obtain ⟨hxC,hxImm,hTr,hGap⟩ := hAll x hx
  refine ⟨hxC,hxImm,?_⟩
  intro w
  have hRχ : nativeHoferChartReeb R (ι p) (χ (ι x))=
      mfderiv IE IE (χ : M→E) (ι x) (R.atPoint (ι x)) := by
    unfold nativeHoferChartReeb
    rw [χ.left_inv hxC]
    rfl
  refine ⟨fun he=>hTr ⟨w,he⟩,?_⟩
  rw [←hRχ]
  exact hGap w

#print axioms genuine_immersed_characteristic_singularity_has_transverse_actual_disk_patch
end ActualHoferNativeOriginalSingularReebTransverseOpenPatchRaw

import CannasHarness.Chapter24ActualSO3SmoothKks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Matrix

namespace CannasHarness.Chapter24ActualSO3SmoothKksRaw
open Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3AmbientKks Chapter24ActualSO3AxialKks Chapter24ActualSO3SmoothKks

theorem literal_so3_smooth_chart_kks_raw {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G) :
    let e := rotatedNativeOrbitChart A g
    let F : OrthogonalPlane x → Position := fun s => (e.symm s).val
    ContDiffOn ℝ ∞ (actualOrbitChartKksPullback A g) e.target ∧
      ∀ s ∈ e.target, ∀ v : Fin 2 → OrthogonalPlane x,
        actualOrbitChartKksPullback A g s v =
          inner ℝ (F s) (bookCross (fderiv ℝ F s (v 0)) (fderiv ℝ F s (v 1))) /
            inner ℝ (F s) (F s) := by
  refine ⟨actualOrbitChartKksPullback_smooth A g,?_⟩
  intro s hs v
  rw [actualOrbitChartKksPullback_eq_ambient A g s hs,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    actualAmbientKksForm_eval]
  rfl

theorem literal_so3_native_orbit_kks_kernel_raw {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (p : ActualAxialOrbit x)
    (v : OrthogonalPlane x) :
    (∀ w : OrthogonalPlane x, actualNativeOrbitKks A p ![v,w] = 0) → v = 0 :=
  actualNativeOrbitKks_nondegenerate A p v

#print axioms literal_so3_smooth_chart_kks_raw
#print axioms literal_so3_native_orbit_kks_kernel_raw
end CannasHarness.Chapter24ActualSO3SmoothKksRaw

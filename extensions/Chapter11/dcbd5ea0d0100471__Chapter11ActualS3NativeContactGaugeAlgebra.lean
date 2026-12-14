import CannasHarness.Chapter11ActualS3NativeContactPlaneSplit

/-! Two nonzero covectors with the same literal plane kernel have one
determined scalar ratio. No global transverse field, chartwise choice of
the scalar, or contact-exterior comparison is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates

theorem actual_nonzero_real_covector_has_nonzero_value {Y : Type*}
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (a : Y →L[ℝ] ℝ) (ha : a ≠ 0) : ∃ v : Y, a v ≠ 0 := by
  classical
  by_contra h
  push Not at h
  apply ha
  exact ContinuousLinearMap.ext h

theorem actual_real_covectors_same_kernel_value_at_unit
    {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (a b : Y →L[ℝ] ℝ) (hK : a.toLinearMap.ker = b.toLinearMap.ker)
    (r : Y) (hr : a r = 1) :
    b = (b r) • a := by
  apply ContinuousLinearMap.ext
  intro v
  have ht : v-(a v) • r ∈ a.toLinearMap.ker := by
    change a (v-(a v) • r) = 0
    rw [map_sub,map_smul,hr,smul_eq_mul,mul_one,sub_self]
  have hz : v-(a v) • r ∈ b.toLinearMap.ker := hK ▸ ht
  change b (v-(a v) • r) = 0 at hz
  rw [map_sub,map_smul,smul_eq_mul] at hz
  change b v = b r * a v
  exact (sub_eq_zero.mp hz).trans (mul_comm _ _)

theorem actual_real_covectors_same_kernel_has_unique_coefficient
    {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (a b : Y →L[ℝ] ℝ) (ha : a ≠ 0) (hK : a.toLinearMap.ker = b.toLinearMap.ker) :
    ∃! c : ℝ, b = c • a := by
  obtain ⟨v,hv⟩ := actual_nonzero_real_covector_has_nonzero_value a ha
  let r := (a v)⁻¹ • v
  have hr : a r = 1 := by
    change a ((a v)⁻¹ • v) = 1
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
  refine ⟨b r,actual_real_covectors_same_kernel_value_at_unit a b hK r hr,?_⟩
  intro c hc
  have hh := congrArg (fun T : Y →L[ℝ] ℝ => T r) hc
  change b r = c * a r at hh
  rw [hr,mul_one] at hh
  exact hh.symm

theorem actual_real_covectors_same_kernel_coefficient_ne_zero
    {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    {a b : Y →L[ℝ] ℝ} (ha : a ≠ 0) (hK : a.toLinearMap.ker = b.toLinearMap.ker)
    {c : ℝ} (h : b = c • a) : c ≠ 0 := by
  obtain ⟨v,hv⟩ := actual_nonzero_real_covector_has_nonzero_value a ha
  intro he
  have hb : v ∈ b.toLinearMap.ker := by
    change b v = 0
    rw [h,he,zero_smul]
    rfl
  rw [← hK] at hb
  exact hv hb

theorem actual_real_covector_true_kernel_unchanged_by_nonzero_scalar
    {Y : Type*} [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    (a : Y →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) :
    (c • a).toLinearMap.ker = a.toLinearMap.ker := by
  apply Submodule.ext
  intro v
  change c * a v = 0 ↔ a v = 0
  exact ⟨fun hz => (mul_eq_zero.mp hz).resolve_left hc,fun hz => by rw [hz,mul_zero]⟩

def actualS3NativeSamePlaneGauge (α β : NativeCotangentField)
    (hα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) : S3 → ℝ :=
  fun p => Classical.choose (actual_real_covectors_same_kernel_has_unique_coefficient
    (α p) (β p) (hα p) (hK p))

theorem actual_s3_native_same_plane_gauge_recovers_true_covector
    (α β : NativeCotangentField) (hα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) (p : S3) :
    β p = actualS3NativeSamePlaneGauge α β hα hK p • α p :=
  (Classical.choose_spec (actual_real_covectors_same_kernel_has_unique_coefficient
    (α p) (β p) (hα p) (hK p))).1

theorem actual_s3_native_same_plane_gauge_nonzero_everywhere
    (α β : NativeCotangentField) (hα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) (p : S3) :
    actualS3NativeSamePlaneGauge α β hα hK p ≠ 0 :=
  actual_real_covectors_same_kernel_coefficient_ne_zero (hα p) (hK p)
    (actual_s3_native_same_plane_gauge_recovers_true_covector α β hα hK p)

theorem actual_s3_native_same_plane_gauge_is_unique
    (α β : NativeCotangentField) (hα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (g : S3 → ℝ) (h : ∀ p, β p = g p • α p) : g = actualS3NativeSamePlaneGauge α β hα hK := by
  funext p
  exact (Classical.choose_spec (actual_real_covectors_same_kernel_has_unique_coefficient
    (α p) (β p) (hα p) (hK p))).2 (g p) (h p)

theorem actual_s3_native_same_plane_gauge_true_pullback
    (α β : NativeCotangentField) (hα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualS3NativeCovectorPullback β s hs x =
      actualS3NativeSamePlaneGauge α β hα hK ((actualStereo s hs).symm x) •
        actualS3NativeCovectorPullback α s hs x := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  apply ContinuousLinearMap.ext
  intro v
  change β p (D.symm v) =
    actualS3NativeSamePlaneGauge α β hα hK p * α p (D.symm v)
  rw [actual_s3_native_same_plane_gauge_recovers_true_covector α β hα hK p]
  rfl

theorem actual_s3_nonzero_native_covector_true_stereo_nonzero
    (α : NativeCotangentField) (hα : ∀ p, α p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualS3NativeCovectorPullback α s hs x ≠ 0 := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,Set.mem_univ]
  let D := actualStereoNativeTangentChart s hs p (a.symm.map_source hx)
  intro h
  apply hα p
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : Cov => T (D v)) h
  change α p (D.symm (D v)) = 0 at hv
  rw [D.symm_apply_apply] at hv
  exact hv

#print axioms actual_real_covectors_same_kernel_value_at_unit
#print axioms actual_real_covectors_same_kernel_has_unique_coefficient
#print axioms actual_real_covectors_same_kernel_coefficient_ne_zero
#print axioms actual_real_covector_true_kernel_unchanged_by_nonzero_scalar
#print axioms actualS3NativeSamePlaneGauge
#print axioms actual_s3_native_same_plane_gauge_recovers_true_covector
#print axioms actual_s3_native_same_plane_gauge_nonzero_everywhere
#print axioms actual_s3_native_same_plane_gauge_is_unique
#print axioms actual_s3_native_same_plane_gauge_true_pullback
#print axioms actual_s3_nonzero_native_covector_true_stereo_nonzero
end CannasHarness.Smooth.Ch11ActualS3NativeTangent

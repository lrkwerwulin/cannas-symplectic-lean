import CannasHarness.Chapter13ActualS6StereographicNativeAtlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Actual smooth inclusion and its derivative for the native round S⁶

The chart expression is the literal smooth rational inverse. Its true derivative
injects the chart space onto the derivative kernel of the norm-square level. The
intrinsic manifold inclusion differential has the same true image. This does not
yet transport the embedded J into a smooth intrinsic field.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
open Set Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace
local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "IE7" => 𝓘(ℝ,E7)

local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

abbrev ActualNativeS6Tangent (x : ActualS6) := TangentSpace IS6 x

def actualS6Inclusion : ActualS6 → E7 := Subtype.val

theorem actual_s6_stereo_mdifferentiable (s : ℝ) (hs : s^2=1) :
    (actualS6Stereo s hs).MDifferentiable IS6 IS6 :=
  mdifferentiable_of_mem_atlas (I := IS6) (actual_s6_stereo_chart_mem_atlas s hs)

theorem actual_s6_native_inclusion_smooth : ContMDiff IS6 IE7 ∞ actualS6Inclusion := by
  intro x
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt]
  obtain ⟨s,hs,he⟩ := actual_s6_stereo_chartAt_comes_from_charts x
  rw [extChartAt_coe_symm, he]
  change ContDiffWithinAt ℝ ∞ (actualS6StereoBackAmbient s) _ _
  exact (actual_s6_stereo_back_smooth s).contDiffAt.contDiffWithinAt

/-- The first derivative of the true rational inverse is the actual manifold
inclusion differential composed with the genuine inverse chart differential. -/
theorem actual_s6_native_incl_mfderiv_in_inverse_chart (s : ℝ) (hs : s^2=1)
    (v : ActualS6Model) :
    fderiv ℝ (actualS6StereoBackAmbient s) v =
      (mfderiv IS6 IE7 actualS6Inclusion (actualS6StereoBack s hs v)).comp
        (mfderiv IS6 IS6 ((actualS6Stereo s hs).symm : ActualS6Model → ActualS6) v) := by
  have hv : v ∈ (actualS6Stereo s hs).target := by rw [actual_s6_stereo_target]; trivial
  have hB : MDifferentiableAt IS6 IS6 ((actualS6Stereo s hs).symm : ActualS6Model → ActualS6) v :=
    (actual_s6_stereo_mdifferentiable s hs).mdifferentiableAt_symm hv
  have hI : MDifferentiableAt IS6 IE7 actualS6Inclusion (actualS6StereoBack s hs v) :=
    (actual_s6_native_inclusion_smooth (actualS6StereoBack s hs v)).mdifferentiableAt (by simp)
  have h := mfderiv_comp v hI hB
  rw [mfderiv_eq_fderiv] at h
  exact h

theorem actual_s6_stereo_back_deriv_left_inverse (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    (fderiv ℝ (actualS6StereoForwardAmbient s) (actualS6StereoBackAmbient s v)).comp
      (fderiv ℝ (actualS6StereoBackAmbient s) v) = ContinuousLinearMap.id ℝ ActualS6Model := by
  have ho : IsOpen {x : E7 | actualS6StereoDen s x ≠ 0} :=
    isOpen_ne_fun (actual_s6_stereo_den_smooth s).continuous continuous_const
  have hv : actualS6StereoBackAmbient s v ∈ {x : E7 | actualS6StereoDen s x ≠ 0} := by
    change actualS6StereoDen s (actualS6StereoBackAmbient s v) ≠ 0
    rw [actual_s6_stereo_same_den_on_back s hs]
    exact div_ne_zero (by norm_num) (actual_s6_stereo_back_den_pos v).ne'
  have hF : DifferentiableAt ℝ (actualS6StereoForwardAmbient s) (actualS6StereoBackAmbient s v) :=
    ((actual_s6_stereo_forward_smooth s).contDiffAt (ho.mem_nhds hv)).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (actualS6StereoBackAmbient s) v :=
    (actual_s6_stereo_back_smooth s).contDiffAt.differentiableAt (by simp)
  have h := fderiv_comp v hF hB
  have hf : actualS6StereoForwardAmbient s ∘ actualS6StereoBackAmbient s =
      (id : ActualS6Model → ActualS6Model) :=
    funext (actual_s6_stereo_forward_back s hs)
  rw [hf, fderiv_id] at h
  exact h.symm

theorem actual_s6_stereo_back_deriv_injective (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    Injective (fderiv ℝ (actualS6StereoBackAmbient s) v) := by
  have h : LeftInverse (fderiv ℝ (actualS6StereoForwardAmbient s) (actualS6StereoBackAmbient s v))
      (fderiv ℝ (actualS6StereoBackAmbient s) v) := by
    intro w
    exact congrArg (fun L : ActualS6Model →L[ℝ] ActualS6Model => L w)
      (actual_s6_stereo_back_deriv_left_inverse s hs v)
  exact h.injective

theorem actual_s6_stereo_back_deriv_in_embedded_kernel (s : ℝ) (hs : s^2=1)
    (v w : ActualS6Model) :
    fderiv ℝ (actualS6StereoBackAmbient s) v w ∈
      actualS6EmbeddedTangent (actualS6StereoBack s hs v) := by
  have hf : ((fun y : E7 => ‖y‖^2) ∘ actualS6StereoBackAmbient s) =
      (fun _ : ActualS6Model => (1 : ℝ)) := by
    funext w
    change ‖actualS6StereoBackAmbient s w‖ ^ 2 = 1
    have h := actual_six_sphere_norm (actualS6StereoBack s hs w)
    change ‖actualS6StereoBackAmbient s w‖ = 1 at h
    rw [h, one_pow]
  have hB : DifferentiableAt ℝ (actualS6StereoBackAmbient s) v :=
    (actual_s6_stereo_back_smooth s).contDiffAt.differentiableAt (by simp)
  have h := (actual_seven_norm_sq_hasFDerivAt (actualS6StereoBackAmbient s v)).comp v hB.hasFDerivAt
  rw [hf] at h
  have hz := h.unique (hasFDerivAt_const (1 : ℝ) v)
  change fderiv ℝ (fun y : E7 => ‖y‖^2) (actualS6StereoBackAmbient s v)
    ((fderiv ℝ (actualS6StereoBackAmbient s) v) w) = 0
  rw [(actual_seven_norm_sq_hasFDerivAt (actualS6StereoBackAmbient s v)).fderiv]
  exact congrArg (fun L : ActualS6Model →L[ℝ] ℝ => L w) hz

theorem actual_s6_stereo_back_deriv_image (s : ℝ) (hs : s^2=1) (v : ActualS6Model) :
    (fderiv ℝ (actualS6StereoBackAmbient s) v).toLinearMap.range =
      actualS6EmbeddedTangent (actualS6StereoBack s hs v) := by
  let D := (fderiv ℝ (actualS6StereoBackAmbient s) v).toLinearMap
  have hle : D.range ≤ actualS6EmbeddedTangent (actualS6StereoBack s hs v) := by
    rintro _ ⟨w,rfl⟩
    exact actual_s6_stereo_back_deriv_in_embedded_kernel s hs v w
  have hD : Injective D := actual_s6_stereo_back_deriv_injective s hs v
  have hr : Module.finrank ℝ D.range = 6 :=
    ((LinearEquiv.ofInjective D hD).finrank_eq).symm.trans actual_s6_chart_model_rank
  apply Submodule.eq_of_le_of_finrank_le hle
  rw [actual_six_sphere_tangent_rank, hr]

/-- The actual native inclusion differential is injective and its image is exactly
the actual embedded tangent kernel, with no chart or comparison assumed. -/
theorem actual_s6_native_inclusion_deriv_image (x : ActualS6) :
    Injective (mfderiv IS6 IE7 actualS6Inclusion x) ∧
      (mfderiv IS6 IE7 actualS6Inclusion x).toLinearMap.range =
        actualS6EmbeddedTangent x := by
  obtain ⟨s,hs,he⟩ := actual_s6_stereo_chartAt_comes_from_charts x
  let e := actualS6Stereo s hs
  have hsrc : x ∈ e.source := by
    change x ∈ (actualS6Stereo s hs).source
    rw [← he]
    exact mem_chart_source ActualS6Model x
  let P := (actual_s6_stereo_mdifferentiable s hs).mfderiv hsrc
  let A := mfderiv IS6 IE7 actualS6Inclusion x
  let B := fderiv ℝ (actualS6StereoBackAmbient s) (e x)
  have hx : actualS6StereoBack s hs (e x) = x := e.left_inv hsrc
  have hB : B = A.comp P.symm.toContinuousLinearMap := by
    have h := actual_s6_native_incl_mfderiv_in_inverse_chart s hs (e x)
    rw [hx] at h
    exact h
  have hi : Injective B := actual_s6_stereo_back_deriv_injective s hs (e x)
  constructor
  · intro u v huv
    apply P.injective
    apply hi
    rw [hB]
    change A (P.symm (P u)) = A (P.symm (P v))
    rw [P.symm_apply_apply, P.symm_apply_apply]
    exact huv
  · have hr := actual_s6_stereo_back_deriv_image s hs (e x)
    rw [hx] at hr
    change A.toLinearMap.range = actualS6EmbeddedTangent x
    rw [← hr]
    change A.toLinearMap.range = B.toLinearMap.range
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨P w, ?_⟩
      change B (P w) = A w
      rw [hB]
      change A (P.symm (P w)) = A w
      rw [P.symm_apply_apply]
    · rintro ⟨v,rfl⟩
      refine ⟨P.symm v, ?_⟩
      change A (P.symm v) = B v
      rw [hB]
      rfl

#print axioms actual_s6_stereo_mdifferentiable
#print axioms actual_s6_native_inclusion_smooth
#print axioms actual_s6_native_incl_mfderiv_in_inverse_chart
#print axioms actual_s6_stereo_back_deriv_left_inverse
#print axioms actual_s6_stereo_back_deriv_injective
#print axioms actual_s6_stereo_back_deriv_in_embedded_kernel
#print axioms actual_s6_stereo_back_deriv_image
#print axioms actual_s6_native_inclusion_deriv_image
end CannasHarness.Chapter13ActualSixSphere

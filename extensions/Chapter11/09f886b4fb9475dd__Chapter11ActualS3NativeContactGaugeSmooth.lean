import CannasHarness.Chapter11ActualS3NativeContactGaugeAlgebra
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The unique same-plane multiplier is genuinely smooth on the fixed
S³ manifold. At every point in each true stereographic chart choose one
fixed test vector on which α does not vanish locally; the unique scalar
is the ratio of the two actual evaluations. No transverse field is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter Function
open scoped ContDiff Manifold Topology

local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)
local instance ch11ContactGaugeSmooth_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ContactGaugeSmooth_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_native_same_plane_gauge_is_literal_chart_ratio
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (s : ℝ) (hs : s^2 = 1) (x v : X) (hv : actualS3NativeCovectorPullback α s hs x v ≠ 0) :
    actualS3NativeSamePlaneGauge α β hnα hK ((actualStereo s hs).symm x) =
      actualS3NativeCovectorPullback β s hs x v / actualS3NativeCovectorPullback α s hs x v := by
  apply (eq_div_iff hv).2
  have h := congrArg (fun T : Cov => T v)
    (actual_s3_native_same_plane_gauge_true_pullback α β hnα hK s hs x)
  change actualS3NativeCovectorPullback β s hs x v =
    actualS3NativeSamePlaneGauge α β hnα hK ((actualStereo s hs).symm x) *
      actualS3NativeCovectorPullback α s hs x v at h
  exact h.symm

theorem actual_s3_native_same_plane_gauge_smooth_in_each_true_stereo
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualS3NativeSamePlaneGauge α β hnα hK ∘ (actualStereo s hs).symm) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  obtain ⟨v,hv⟩ := actual_nonzero_real_covector_has_nonzero_value _
    (actual_s3_nonzero_native_covector_true_stereo_nonzero α hnα s hs x)
  let A := fun y => actualS3NativeCovectorPullback α s hs y v
  let B := fun y => actualS3NativeCovectorPullback β s hs y v
  have hA : ContDiff ℝ ∞ A := (hα s hs).clm_apply contDiff_const
  have hB : ContDiff ℝ ∞ B := (hβ s hs).clm_apply contDiff_const
  have hOpen : IsOpen {y | A y ≠ 0} :=
    isClosed_singleton.isOpen_compl.preimage hA.continuous
  have hEq : actualS3NativeSamePlaneGauge α β hnα hK ∘ (actualStereo s hs).symm =ᶠ[𝓝 x]
      fun y => B y / A y := by
    filter_upwards [hOpen.mem_nhds hv] with y hy
    exact actual_s3_native_same_plane_gauge_is_literal_chart_ratio α β hnα hK s hs y v hy
  exact (hB.contDiffAt.div hA.contDiffAt hv).congr_of_eventuallyEq hEq

theorem actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) :
    ContMDiff I₃ I₁ ∞ (actualS3NativeSamePlaneGauge α β hnα hK) := by
  let g := actualS3NativeSamePlaneGauge α β hnα hK
  have hAt (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
      ContMDiffAt I₃ I₁ ∞ g p := by
    let a := actualStereo s hs
    have hAtl : a ∈ atlas X S3 := ⟨s,hs,rfl⟩
    have hC : ContMDiffAt I₃ (𝓘(ℝ, X)) ∞ (a : S3 → X) p :=
      contMDiffAt_of_mem_maximalAtlas (I := I₃) (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) hAtl) hp
    have hG : ContMDiffAt (𝓘(ℝ, X)) I₁ ∞ (g ∘ a.symm) (a p) :=
      (actual_s3_native_same_plane_gauge_smooth_in_each_true_stereo α β hnα hα hβ hK s hs).contDiffAt.contMDiffAt
    refine (hG.comp p hC).congr_of_eventuallyEq ?_
    filter_upwards [a.open_source.mem_nhds hp] with y hy
    change g y = g (a.symm (a y))
    rw [a.left_inv hy]
  intro p
  rcases actual_native_covector_stereo_cover p with hN | hS
  · exact hAt 1 actualNorthSign p hN
  · exact hAt (-1) actualSouthSign p hS

theorem actual_s3_native_contact_plane_has_unique_smooth_nonzero_gauge
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) :
    ∃! g : S3 → ℝ, ContMDiff I₃ I₁ ∞ g ∧ (∀ p, g p ≠ 0) ∧ (∀ p, β p = g p • α p) := by
  refine ⟨actualS3NativeSamePlaneGauge α β hnα hK,
    ⟨actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth α β hnα hα hβ hK,
      actual_s3_native_same_plane_gauge_nonzero_everywhere α β hnα hK,
      actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK⟩,?_⟩
  intro g hg
  exact actual_s3_native_same_plane_gauge_is_unique α β hnα hK g hg.2.2

theorem actual_s3_native_same_plane_gauge_preserves_coorientation_iff_positive
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p) :
    (∀ p, 0 < actualS3NativeSamePlaneGauge α β hnα hK p) ↔
      ∀ (p : S3) (v : ActualS3Tangent p), 0 < α p v ↔ 0 < β p v := by
  constructor
  · intro hg p v
    rw [actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK p]
    change 0 < α p v ↔ 0 < actualS3NativeSamePlaneGauge α β hnα hK p * α p v
    exact (mul_pos_iff_of_pos_left (hg p)).symm
  · intro h p
    obtain ⟨v,hv⟩ := actual_nonzero_real_covector_has_nonzero_value (α p) (hnα p)
    let r := (α p v)⁻¹ • v
    have hr : α p r = 1 := by
      change α p ((α p v)⁻¹ • v) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]
    have h₁ : 0 < α p r := by rw [hr]; exact zero_lt_one
    have h₂ := (h p r).mp h₁
    rw [actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK p] at h₂
    change 0 < actualS3NativeSamePlaneGauge α β hnα hK p * α p r at h₂
    rwa [hr,mul_one] at h₂

#print axioms actual_s3_native_same_plane_gauge_is_literal_chart_ratio
#print axioms actual_s3_native_same_plane_gauge_smooth_in_each_true_stereo
#print axioms actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth
#print axioms actual_s3_native_contact_plane_has_unique_smooth_nonzero_gauge
#print axioms actual_s3_native_same_plane_gauge_preserves_coorientation_iff_positive
end CannasHarness.Smooth.Ch11ActualS3NativeTangent

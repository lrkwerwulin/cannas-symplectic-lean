import CannasHarness.Chapter11ActualCharacteristicNormalizedLinkHomotopy
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicPullback

/-! The genuine normalized boundary of the original embedded surface
characteristic generator is joined to the same actual invertible
linearization. The linear endpoint is a true homeomorphism of the
norm-unit link; no degree or orientation class is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set unitInterval
open scoped Topology ContDiff Manifold

local instance ch11CharacteristicLinearization_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11CharacteristicLinearization_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_surface_link_vector_ne_zero (p : ActualSurfaceUnitLink) :
    (p : ActualSurfaceCoord) ≠ 0 := by
  intro h
  have h1 := p.2
  rw [h,norm_zero] at h1
  exact zero_ne_one h1

def actualSurfaceNormalizedLinearLinkMap (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) :
    C(ActualSurfaceUnitLink, ActualSurfaceUnitLink) := by
  let f : ActualSurfaceUnitLink → ActualSurfaceCoord := fun p => D (p : ActualSurfaceCoord)
  have hC : Continuous f := D.continuous.comp continuous_subtype_val
  have hN (p : ActualSurfaceUnitLink) : f p ≠ 0 := by
    intro h
    apply actual_surface_link_vector_ne_zero p
    apply D.injective
    rw [map_zero]
    exact h
  have hM : Continuous (fun p => actualSurfaceLinkNormalize (f p)) :=
    ((continuous_norm.comp hC).inv₀ fun p => norm_ne_zero_iff.mpr (hN p)).smul hC
  exact ⟨fun p => ⟨actualSurfaceLinkNormalize (f p),actual_surface_link_normalize_norm_one (hN p)⟩,
    hM.subtype_mk _⟩

theorem actual_surface_normalized_linear_link_map_inverse
    (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) (p : ActualSurfaceUnitLink) :
    actualSurfaceNormalizedLinearLinkMap D.symm (actualSurfaceNormalizedLinearLinkMap D p) = p := by
  apply Subtype.ext
  let u : ActualSurfaceCoord := p
  have hNu : D u ≠ 0 := by
    intro h
    apply actual_surface_link_vector_ne_zero p
    apply D.injective
    rw [map_zero]
    exact h
  have hNorm : 0 < ‖D u‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hNu)
  change actualSurfaceLinkNormalize (D.symm (actualSurfaceLinkNormalize (D u))) = u
  rw [show actualSurfaceLinkNormalize (D u) = ‖D u‖⁻¹ • D u from rfl,
    map_smul,D.symm_apply_apply,actual_surface_link_normalize_pos_smul _ hNorm]
  change ‖u‖⁻¹ • u = u
  rw [show ‖u‖ = 1 from p.2,inv_one,one_smul]

def actualSurfaceNormalizedLinearLinkHomeomorph (D : ActualSurfaceCoord ≃L[ℝ] ActualSurfaceCoord) :
    ActualSurfaceUnitLink ≃ₜ ActualSurfaceUnitLink where
  toFun := actualSurfaceNormalizedLinearLinkMap D
  invFun := actualSurfaceNormalizedLinearLinkMap D.symm
  left_inv := actual_surface_normalized_linear_link_map_inverse D
  right_inv := fun p => by
    simpa only [ContinuousLinearEquiv.symm_symm] using actual_surface_normalized_linear_link_map_inverse D.symm p
  continuous_toFun := (actualSurfaceNormalizedLinearLinkMap D).continuous
  continuous_invFun := (actualSurfaceNormalizedLinearLinkMap D.symm).continuous

structure ActualSurfaceCharacteristicLinearizationLink
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (U : Set ActualSurfaceCoord) (x : ActualSurfaceCoord)
    (hDet : (fderiv ℝ W x).det ≠ 0) where
  radius : ℝ
  radius_pos : 0 < radius
  source_contains_closed_norm_window : ∀ v : ActualSurfaceCoord, ‖v‖ ≤ radius → x+v ∈ U
  quantitative_lower_bound : ∀ (s : I) (v : ActualSurfaceCoord), ‖v‖ ≤ radius →
    (actualSurfaceLinearCofactorBound ((fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hDet) / 2) * ‖v‖ ≤
      ‖actualCharacteristicLinearizationBlend W x (fderiv ℝ W x) s v‖
  joint_map : ActualSurfaceLinkFamily radius
  literal_family : ∀ (s : I) (r : ActualSurfaceLinkRadii radius) (p : ActualSurfaceUnitLink),
    (joint_map (s,(r,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize
      (actualCharacteristicLinearizationBlend W x (fderiv ℝ W x) s ((r : ℝ) • (p : ActualSurfaceCoord)))
  linear_endpoint : ∀ (r : ActualSurfaceLinkRadii radius) (p : ActualSurfaceUnitLink),
    joint_map (0,(r,p)) =
      actualSurfaceNormalizedLinearLinkHomeomorph ((fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hDet) p
  original_endpoint : ∀ (r : ActualSurfaceLinkRadii radius) (p : ActualSurfaceUnitLink),
    (joint_map (1,(r,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize
      (W (x+(r : ℝ) • (p : ActualSurfaceCoord)))

theorem actual_surface_characteristic_linearization_link_at_nondegenerate_zero
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hU : IsOpen U) (hW : ContinuousOn W U) {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hDiff : DifferentiableAt ℝ W x) (hZero : W x = 0) (hDet : (fderiv ℝ W x).det ≠ 0) :
    Nonempty (ActualSurfaceCharacteristicLinearizationLink W U x hDet) := by
  let D := (fderiv ℝ W x).toContinuousLinearEquivOfDetNeZero hDet
  let c := actualSurfaceLinearCofactorBound D / 2
  have hc : 0<c := div_pos (actual_surface_linear_cofactor_bound_pos D) zero_lt_two
  obtain ⟨r,hr,hWin⟩ := actual_surface_characteristic_has_fixed_linearization_window hU hx hDiff hZero hDet
  have hS (v : ActualSurfaceCoord) (hv : ‖v‖≤r) : x+v ∈ U := (hWin v hv).1
  have hL (s : I) (v : ActualSurfaceCoord) (hv : ‖v‖≤r) :
      c * ‖v‖ ≤ ‖actualCharacteristicLinearizationBlend W x (fderiv ℝ W x) s v‖ :=
    (hWin v hv).2 s
  obtain ⟨H,hF,h₀,h₁⟩ := actual_characteristic_normalized_link_family_all_radii hW x
    (fderiv ℝ W x) r c hc hS hL
  refine ⟨⟨r,hr,hS,hL,H,hF,?_,h₁⟩⟩
  intro a p
  apply Subtype.ext
  change (H (0,(a,p)) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (D (p : ActualSurfaceCoord))
  exact h₀ a p

theorem actual_s3_nondegenerate_original_characteristic_zero_has_true_normalized_link_homotopy
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source)
    {x : ActualSurfaceCoord} (hx : x ∈ U)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0)
    (hDet : (fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x).det ≠ 0) :
    Nonempty (ActualSurfaceCharacteristicLinearizationLink
      (actualS3CharacteristicSurfaceGenerator α ι s hs) U x hDet) := by
  have hW := actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hChart
  exact actual_surface_characteristic_linearization_link_at_nondegenerate_zero hU hW.continuousOn hx
    ((hW.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) hZero hDet

theorem actual_surface_characteristic_link_at_any_two_good_radii_is_joined
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord} {x : ActualSurfaceCoord}
    {hDet : (fderiv ℝ W x).det ≠ 0} (M : ActualSurfaceCharacteristicLinearizationLink W U x hDet)
    (r₀ r₁ : ActualSurfaceLinkRadii M.radius) :
    ∃ H : C(I × ActualSurfaceUnitLink, ActualSurfaceUnitLink),
      (∀ p : ActualSurfaceUnitLink,
        (H (0,p) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r₀ : ℝ) • (p : ActualSurfaceCoord)))) ∧
      (∀ p : ActualSurfaceUnitLink,
        (H (1,p) : ActualSurfaceCoord) = actualSurfaceLinkNormalize (W (x+(r₁ : ℝ) • (p : ActualSurfaceCoord)))) :=
  ⟨actualSurfaceNormalizedLinkRadiusHomotopy M.joint_map r₀ r₁,
    fun p => (actual_surface_normalized_link_radius_homotopy_literal_endpoints
      M.joint_map M.original_endpoint r₀ r₁ p).1,
    fun p => (actual_surface_normalized_link_radius_homotopy_literal_endpoints
      M.joint_map M.original_endpoint r₀ r₁ p).2⟩

#print axioms actualSurfaceNormalizedLinearLinkHomeomorph
#print axioms actual_surface_characteristic_linearization_link_at_nondegenerate_zero
#print axioms actual_s3_nondegenerate_original_characteristic_zero_has_true_normalized_link_homotopy
#print axioms actual_surface_characteristic_link_at_any_two_good_radii_is_joined
end CannasHarness.Smooth.Ch11ActualS3NativeTangent

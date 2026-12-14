import CannasHarness.Chapter11ActualSmoothMeshParametricLimit
import CannasHarness.Chapter11ActualS3RadialTwoSignedIdentity

/-! The actual radial primitive of a smooth closed two-form in the
real stereographic three-space. It is the limit of finite equal
meshes, is genuinely smooth, and has the given native alternating
exterior derivative on the entire chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3RadialTwo
open Ch11ActualS3PrimitiveCoordinates Ch11ActualRadialMesh
open Set Filter
open scoped ContDiff Topology BigOperators

def signedAltSpatialDerivative : (X →L[ℝ] Cov) →L[ℝ] AltTwo :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).comp
    (ContinuousLinearMap.compL ℝ X Cov AltOne covToActualOne)

theorem actual_coordinate_exterior_of_true_spatial_jet {A : X → Cov}
    {D : X →L[ℝ] Cov} {x : X} (hA : HasFDerivAt A D x) :
    actualCoordinateExterior A x = signedAltSpatialDerivative D := by
  calc
    actualCoordinateExterior A x =
        ContinuousAlternatingMap.alternatizeUncurryFin (covToActualOne.comp D) := by
      rw [actualCoordinateExterior,(covToActualOne.hasFDerivAt.comp x hA).fderiv]
    _ = signedAltSpatialDerivative D := rfl

theorem actual_alt_spatial_derivative_maps_finite_mesh (F : ℝ → (X →L[ℝ] Cov)) (N : ℕ) :
    signedAltSpatialDerivative (meshAverage F N) =
      meshAverage (fun t => signedAltSpatialDerivative (F t)) N := by
  simp only [meshAverage,map_smul,map_sum]

theorem actual_radial_two_alt_of_joint_jet {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (hclosed : ∀ x, actualCoordinateExteriorTwo Ω x = 0)
    (p x : X) (t : ℝ) :
    signedAltSpatialDerivative (jointMeshSpatialDerivative (radialTwoIntegrand Ω p) (x,t)) =
      radialTwoEndpointDerivative Ω p (x,t) := by
  have hJ := actual_spatial_slice_hasFDerivAt
    ((actual_radial_two_integrand_smooth hΩ p).differentiable (by simp) (x,t))
  rw [← actual_coordinate_exterior_of_true_spatial_jet hJ]
  exact actual_radial_two_signed_spatial_exterior hΩ hclosed p x t

theorem actual_radial_two_endpoint_mesh_tendsto {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (p x : X) :
    Tendsto (fun n : ℕ => meshAverage (fun t => radialTwoEndpointDerivative Ω p (x,t)) (n+1))
      atTop (𝓝 (Ω x)) := by
  have hU := actual_equal_mesh_uniform_on_compact_parameters (isCompact_singleton (x := x))
    (actual_radial_two_endpoint_derivative_continuous hΩ p).continuousOn
    (fun y _ t _ => actual_radial_two_endpoint_has_time_derivative hΩ p y t)
  have h := hU.tendsto_at (Set.mem_singleton x)
  simpa [radialTwoEndpoint,twoRay] using h

def actualRadialTwoPrimitive (Ω : X → AltTwo) (p : X) : X → Cov :=
  jointMeshLimit (radialTwoIntegrand Ω p)

theorem actual_radial_two_primitive_smooth {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (p : X) : ContDiff ℝ ∞ (actualRadialTwoPrimitive Ω p) :=
  actual_joint_mesh_limit_smooth (actual_radial_two_integrand_smooth hΩ p)

theorem actual_radial_two_primitive_exterior {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (hclosed : ∀ x, actualCoordinateExteriorTwo Ω x = 0)
    (p x : X) : actualCoordinateExterior (actualRadialTwoPrimitive Ω p) x = Ω x := by
  let G := radialTwoIntegrand Ω p
  let H := jointMeshSpatialDerivative G
  have hs : ContDiff ℝ ∞ G := actual_radial_two_integrand_smooth hΩ p
  have hsH : ContDiff ℝ ∞ H := actual_jointMeshSpatialDerivative_contDiff hs (by simp)
  have hJ : HasFDerivAt (actualRadialTwoPrimitive Ω p) (jointMeshLimit H x) x :=
    actual_joint_mesh_limit_has_true_spatial_derivative (hs.differentiable (by simp)) hsH.continuous x
  have hmesh := (actual_joint_mesh_limit_uniform_on_compact (isCompact_singleton (x := x))
    hsH.continuous.continuousOn).tendsto_at (Set.mem_singleton x)
  have hmap := (signedAltSpatialDerivative.continuous.tendsto (jointMeshLimit H x)).comp hmesh
  have heq : (signedAltSpatialDerivative ∘
      (fun n : ℕ => meshAverage (fun t => H (x,t)) (n+1))) =
      (fun n : ℕ => meshAverage (fun t => radialTwoEndpointDerivative Ω p (x,t)) (n+1)) := by
    funext n
    change signedAltSpatialDerivative (meshAverage (fun t => H (x,t)) (n+1)) = _
    rw [actual_alt_spatial_derivative_maps_finite_mesh]
    exact congrArg (fun F : ℝ → AltTwo => meshAverage F (n+1))
      (funext fun t => actual_radial_two_alt_of_joint_jet hΩ hclosed p x t)
  rw [actual_coordinate_exterior_of_true_spatial_jet hJ]
  rw [heq] at hmap
  exact tendsto_nhds_unique hmap (actual_radial_two_endpoint_mesh_tendsto hΩ p x)

theorem actual_closed_two_form_on_stereographic_three_space_has_smooth_primitive
    {Ω : X → AltTwo} (hΩ : ContDiff ℝ ∞ Ω)
    (hclosed : ∀ x, actualCoordinateExteriorTwo Ω x = 0) :
    ∃ A : X → Cov, ContDiff ℝ ∞ A ∧ ∀ x, actualCoordinateExterior A x = Ω x :=
  ⟨actualRadialTwoPrimitive Ω 0, actual_radial_two_primitive_smooth hΩ 0,
    actual_radial_two_primitive_exterior hΩ hclosed 0⟩

#print axioms actual_coordinate_exterior_of_true_spatial_jet
#print axioms actual_alt_spatial_derivative_maps_finite_mesh
#print axioms actual_radial_two_alt_of_joint_jet
#print axioms actual_radial_two_endpoint_mesh_tendsto
#print axioms actual_radial_two_primitive_smooth
#print axioms actual_radial_two_primitive_exterior
#print axioms actual_closed_two_form_on_stereographic_three_space_has_smooth_primitive
end CannasHarness.Smooth.Ch11ActualS3RadialTwo

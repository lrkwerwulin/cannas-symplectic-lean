import CannasHarness.Chapter13ActualS6NativeInclusionDerivative

/-!
# Actual intrinsic pointwise transport of J on S⁶

Use the real manifold derivative of the literal smooth inclusion, not an assumed
identification or an abstract replacement tangent bundle. Its actual range is the
native regular-level kernel already used for the seven-dimensional cross product.
The pointwise continuous linear equivalence is proved and used in both directions.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
open Function
open scoped ContDiff Manifold RealInnerProductSpace
namespace CannasHarness.Chapter13ActualSixSphere

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace

local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "IE7" => 𝓘(ℝ,E7)

local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

abbrev actualS6InclusionDerivative (x : ActualS6) : ActualNativeS6Tangent x →L[ℝ] E7 :=
  mfderiv IS6 IE7 actualS6Inclusion x

def actualS6InclIntoEmbeddedTangent (x : ActualS6) :
    ActualNativeS6Tangent x →L[ℝ] actualS6EmbeddedTangent x :=
  (actualS6InclusionDerivative x).codRestrict (actualS6EmbeddedTangent x) (fun v => by
    rw [← (actual_s6_native_inclusion_deriv_image x).2]
    exact ⟨v,rfl⟩)

theorem actual_s6_incl_into_embedded_apply (x : ActualS6) (v : ActualNativeS6Tangent x) :
    (actualS6InclIntoEmbeddedTangent x v : E7) = actualS6InclusionDerivative x v := rfl

theorem actual_s6_incl_into_embedded_bijective (x : ActualS6) :
    Bijective (actualS6InclIntoEmbeddedTangent x) := by
  constructor
  · intro u v huv
    apply (actual_s6_native_inclusion_deriv_image x).1
    exact congrArg (fun w : actualS6EmbeddedTangent x => (w : E7)) huv
  · intro v
    have hv : (v : E7) ∈ (actualS6InclusionDerivative x).toLinearMap.range :=
      Eq.mpr (congrArg (fun S : Submodule ℝ E7 => (v : E7) ∈ S)
        (actual_s6_native_inclusion_deriv_image x).2) v.property
    obtain ⟨u,hu⟩ := hv
    exact ⟨u,Subtype.ext hu⟩

/-- Inverse to the genuine derivative on its precise embedded target. -/
def actualS6TangentToEmbedded (x : ActualS6) :
    ActualNativeS6Tangent x ≃L[ℝ] actualS6EmbeddedTangent x := by
  letI : T2Space (ActualNativeS6Tangent x) := by
    change T2Space ActualS6Model
    infer_instance
  letI : FiniteDimensional ℝ (ActualNativeS6Tangent x) := by
    change FiniteDimensional ℝ ActualS6Model
    infer_instance
  exact (LinearEquiv.ofBijective (actualS6InclIntoEmbeddedTangent x).toLinearMap
    (actual_s6_incl_into_embedded_bijective x)).toContinuousLinearEquiv

theorem actual_s6_tangent_to_embedded_apply (x : ActualS6) (v : ActualNativeS6Tangent x) :
    (actualS6TangentToEmbedded x v : E7) = actualS6InclusionDerivative x v := rfl

theorem actual_s6_tangent_to_embedded_inverse_apply (x : ActualS6)
    (v : actualS6EmbeddedTangent x) :
    actualS6InclusionDerivative x ((actualS6TangentToEmbedded x).symm v) = (v : E7) := by
  rw [← actual_s6_tangent_to_embedded_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- Transport the exact rooted embedded (x \times {}) using the true inclusion. -/
def actualS6NativeJ (x : ActualS6) : ActualNativeS6Tangent x →L[ℝ] ActualNativeS6Tangent x :=
  (actualS6TangentToEmbedded x).symm.toContinuousLinearMap.comp
    ((actualS6EmbeddedJ x).comp (actualS6TangentToEmbedded x).toContinuousLinearMap)

theorem actual_s6_native_J_transport (x : ActualS6) (v : ActualNativeS6Tangent x) :
    actualS6TangentToEmbedded x (actualS6NativeJ x v) =
      actualS6EmbeddedJ x (actualS6TangentToEmbedded x v) :=
  (actualS6TangentToEmbedded x).apply_symm_apply _

theorem actual_s6_native_J_intertwines (x : ActualS6) (v : ActualNativeS6Tangent x) :
    actualS6InclusionDerivative x (actualS6NativeJ x v) =
      actualCrossSeven (x : E7) (actualS6InclusionDerivative x v) := by
  rw [← actual_s6_tangent_to_embedded_apply x (actualS6NativeJ x v),
    actual_s6_native_J_transport, actual_six_sphere_embedded_J_apply,
    actual_s6_tangent_to_embedded_apply]

theorem actual_s6_native_J_square (x : ActualS6) (v : ActualNativeS6Tangent x) :
    actualS6NativeJ x (actualS6NativeJ x v) = -v := by
  apply (actualS6TangentToEmbedded x).injective
  rw [actual_s6_native_J_transport, actual_s6_native_J_transport,
    actual_six_sphere_embedded_J_sq, map_neg]

theorem actual_s6_native_J_metric (x : ActualS6) (u v : ActualNativeS6Tangent x) :
    ⟪actualS6InclusionDerivative x (actualS6NativeJ x u),
      actualS6InclusionDerivative x (actualS6NativeJ x v)⟫ =
    ⟪actualS6InclusionDerivative x u,actualS6InclusionDerivative x v⟫ := by
  have h := actual_six_sphere_embedded_J_isometry x
    (actualS6TangentToEmbedded x u) (actualS6TangentToEmbedded x v)
  simpa only [← actual_s6_native_J_transport, actual_s6_tangent_to_embedded_apply] using h

theorem actual_s6_native_J_unique (x : ActualS6)
    (K : ActualNativeS6Tangent x →L[ℝ] ActualNativeS6Tangent x)
    (h : ∀ v, actualS6InclusionDerivative x (K v) =
      actualCrossSeven (x : E7) (actualS6InclusionDerivative x v)) :
    K = actualS6NativeJ x := by
  apply ContinuousLinearMap.ext
  intro v
  apply (actual_s6_native_inclusion_deriv_image x).1
  exact (h v).trans (actual_s6_native_J_intertwines x v).symm

#print axioms actualS6InclIntoEmbeddedTangent
#print axioms actual_s6_incl_into_embedded_apply
#print axioms actual_s6_incl_into_embedded_bijective
#print axioms actualS6TangentToEmbedded
#print axioms actual_s6_tangent_to_embedded_apply
#print axioms actual_s6_tangent_to_embedded_inverse_apply
#print axioms actualS6NativeJ
#print axioms actual_s6_native_J_transport
#print axioms actual_s6_native_J_intertwines
#print axioms actual_s6_native_J_square
#print axioms actual_s6_native_J_metric
#print axioms actual_s6_native_J_unique
end CannasHarness.Chapter13ActualSixSphere

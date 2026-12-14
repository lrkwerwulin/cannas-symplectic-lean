import CannasHarness.Chapter11OriginalHopfS3ContactPositive
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! The printed §11.3 neighborhood statement in the actual
uniform convergence topology on continuous ambient-valued
tangent fields of the real unit S³; no topology of maps is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11OriginalHopfPositive

abbrev UniformAmbientFields := UniformFun ActualUnitSphere Ambient

def ActualContinuousTangentField (X : UniformAmbientFields) : Prop :=
  Continuous (UniformFun.toFun X) ∧
    ∀ p, IsActualSphereTangent p (UniformFun.toFun X p)

abbrev ActualSphereContinuousFields :=
  {X : UniformAmbientFields // ActualContinuousTangentField X}

def originalHopfTangentSection : ActualSphereContinuousFields :=
  ⟨UniformFun.ofFun originalHopfField,
    original_hopf_field_is_continuous, original_hopf_field_is_actual_sphere_tangent⟩

def actualUniformRadiusAtHopf (δ : ℝ) : Set ActualSphereContinuousFields :=
  {X | ∀ p, dist (originalHopfField p) (UniformFun.toFun X.1 p) < δ}

def actualPositiveRelativeFields : Set ActualSphereContinuousFields :=
  {X | ∀ p, 0 < originalContactValue p (UniformFun.toFun X.1 p)}

theorem actual_radius_at_hopf_is_uniform_neighborhood {δ : ℝ} (hδ : 0 < δ) :
    actualUniformRadiusAtHopf δ ∈ 𝓝 originalHopfTangentSection := by
  let H := UniformFun.hasBasis_nhds_of_basis ActualUnitSphere Ambient
    (UniformFun.ofFun originalHopfField) (Metric.uniformity_basis_dist (α := Ambient))
  have hB : {F : UniformAmbientFields | ∀ p,
      dist (originalHopfField p) (UniformFun.toFun F p) < δ} ∈
      𝓝 (UniformFun.ofFun originalHopfField) := H.mem_of_mem hδ
  have hF : Tendsto (Subtype.val : ActualSphereContinuousFields → UniformAmbientFields)
      (𝓝 originalHopfTangentSection) (𝓝 (UniformFun.ofFun originalHopfField)) :=
    continuous_subtype_val.continuousAt
  exact hF hB

theorem original_open_euclidean_radius_two_fields_are_positive :
    actualUniformRadiusAtHopf 2 ⊆ actualPositiveRelativeFields := by
  intro X hX p
  have hd := hX p
  rw [dist_comm,dist_eq_norm] at hd
  have hP := original_hopf_uniform_positive_margin p (UniformFun.toFun X.1 p) le_rfl
  linarith only [hd,hP]

theorem original_p66_hopf_has_actual_uniform_positive_tangent_field_neighborhood :
    actualPositiveRelativeFields ∈ 𝓝 originalHopfTangentSection :=
  Filter.mem_of_superset (actual_radius_at_hopf_is_uniform_neighborhood (by norm_num : (0 : ℝ) < 2))
    original_open_euclidean_radius_two_fields_are_positive

def actualZeroTangentSection : ActualSphereContinuousFields :=
  ⟨UniformFun.ofFun (fun _ => 0), continuous_const,
    fun p => (original_hopf_radius_two_sharp p).1⟩

def actualSphereCoordinatePoint : ActualUnitSphere :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem original_no_larger_open_euclidean_radius_for_all_tangent_fields
    {r : ℝ} (hr : 2 < r) :
    actualZeroTangentSection ∈ actualUniformRadiusAtHopf r ∧
      actualZeroTangentSection ∉ actualPositiveRelativeFields := by
  refine ⟨?_,?_⟩
  · intro p
    change dist (originalHopfField p) (0 : Ambient) < r
    rw [dist_zero_right, original_hopf_true_ambient_norm_is_two]
    exact hr
  · intro h
    have hp := h actualSphereCoordinatePoint
    change 0 < originalContactValue actualSphereCoordinatePoint 0 at hp
    rw [(original_hopf_radius_two_sharp actualSphereCoordinatePoint).2.2] at hp
    exact (lt_irrefl (0 : ℝ)) hp

#print axioms actual_radius_at_hopf_is_uniform_neighborhood
#print axioms original_open_euclidean_radius_two_fields_are_positive
#print axioms original_p66_hopf_has_actual_uniform_positive_tangent_field_neighborhood
#print axioms original_no_larger_open_euclidean_radius_for_all_tangent_fields
end CannasHarness.Smooth.Ch11OriginalHopfPositive

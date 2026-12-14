import CannasHarness.Chapter11ActualPolynomialContactTwistModel
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicPullback
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The literal Euclidean closed unit disk is smoothly embedded as
the graph z=x²+y². The characteristic covector is its genuine graph
pullback, and its only zero on the disk is the interior origin. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set Metric Topology
open scoped ContDiff BigOperators

def twistDiskRadiusSq (u : ActualSurfaceCoord) : ℝ := u 0 ^ 2 + u 1 ^ 2

def actualTwistClosedDisk : Set ActualSurfaceCoord := {u | twistDiskRadiusSq u ≤ 1}
def actualTwistBoundary : Set ActualSurfaceCoord := {u | twistDiskRadiusSq u = 1}

def actualTwistDiskEuclideanCoordinates : ActualSurfaceCoord ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

theorem actual_twist_disk_true_euclidean_norm (u : ActualSurfaceCoord) :
    ‖actualTwistDiskEuclideanCoordinates u‖ ^ 2 = twistDiskRadiusSq u := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

theorem actual_twist_closed_disk_is_real_unit_ball :
    actualTwistClosedDisk = actualTwistDiskEuclideanCoordinates ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext u
  change twistDiskRadiusSq u ≤ 1 ↔ actualTwistDiskEuclideanCoordinates u ∈ Metric.closedBall 0 1
  rw [Metric.mem_closedBall,dist_zero_right,← actual_twist_disk_true_euclidean_norm]
  simpa only [one_pow] using
    (sq_le_sq₀ (norm_nonneg (actualTwistDiskEuclideanCoordinates u)) (zero_le_one' ℝ))

theorem actual_twist_boundary_is_disk_frontier :
    frontier actualTwistClosedDisk = actualTwistBoundary := by
  let e := actualTwistDiskEuclideanCoordinates.toHomeomorph
  rw [actual_twist_closed_disk_is_real_unit_ball]
  change frontier (e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = _
  rw [← e.preimage_frontier,frontier_closedBall _ one_ne_zero]
  ext u
  change actualTwistDiskEuclideanCoordinates u ∈ Metric.sphere 0 1 ↔ twistDiskRadiusSq u = 1
  rw [Metric.mem_sphere,dist_zero_right,← actual_twist_disk_true_euclidean_norm]
  symm
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (actualTwistDiskEuclideanCoordinates u)) (zero_le_one' ℝ))

theorem actual_twist_origin_is_inside_disk :
    (0 : ActualSurfaceCoord) ∈ interior actualTwistClosedDisk := by
  let e := actualTwistDiskEuclideanCoordinates.toHomeomorph
  rw [actual_twist_closed_disk_is_real_unit_ball]
  change (0 : ActualSurfaceCoord) ∈ interior (e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [← e.preimage_interior,interior_closedBall _ one_ne_zero]
  change actualTwistDiskEuclideanCoordinates 0 ∈ Metric.ball 0 1
  rw [map_zero]
  exact Metric.mem_ball_self zero_lt_one

theorem actual_twist_closed_disk_compact : IsCompact actualTwistClosedDisk := by
  let e := actualTwistDiskEuclideanCoordinates.toHomeomorph
  rw [actual_twist_closed_disk_is_real_unit_ball]
  change IsCompact (e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  rw [← e.image_symm]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image e.symm.continuous

def twistSurfaceProjection (i : Fin 2) : ActualSurfaceCov := ContinuousLinearMap.proj i

def actualTwistDiskGraph (u : ActualSurfaceCoord) : X := ![u 0,u 1,twistDiskRadiusSq u]

theorem actual_twist_disk_graph_smooth : ContDiff ℝ ∞ actualTwistDiskGraph := by
  have h0 : ContDiff ℝ ∞ (fun u : ActualSurfaceCoord => u 0) := (twistSurfaceProjection 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun u : ActualSurfaceCoord => u 1) := (twistSurfaceProjection 1).contDiff
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact (h0.pow 2).add (h1.pow 2)

theorem actual_twist_disk_graph_embedded : IsEmbedding actualTwistDiskGraph := by
  let P : X → ActualSurfaceCoord := fun z => ![z 0,z 1]
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply (0 : Fin 3)
    · exact continuous_apply (1 : Fin 3)
  have hL : Function.LeftInverse P actualTwistDiskGraph := by
    intro u
    funext i
    fin_cases i <;> rfl
  exact hL.isEmbedding hP actual_twist_disk_graph_smooth.continuous

theorem actual_twist_disk_graph_restricted_is_embedding :
    IsEmbedding (fun u : actualTwistClosedDisk => actualTwistDiskGraph u) :=
  actual_twist_disk_graph_embedded.comp IsEmbedding.subtypeVal

def twistDiskRadiusDerivative (u : ActualSurfaceCoord) : ActualSurfaceCov :=
  (2 * u 0) • twistSurfaceProjection 0 + (2 * u 1) • twistSurfaceProjection 1

theorem actual_twist_disk_radius_has_true_fderiv (u : ActualSurfaceCoord) :
    HasFDerivAt twistDiskRadiusSq (twistDiskRadiusDerivative u) u := by
  have h0 : HasFDerivAt (fun u : ActualSurfaceCoord => u 0) (twistSurfaceProjection 0) u :=
    (twistSurfaceProjection 0).hasFDerivAt
  have h1 : HasFDerivAt (fun u : ActualSurfaceCoord => u 1) (twistSurfaceProjection 1) u :=
    (twistSurfaceProjection 1).hasFDerivAt
  let C : ActualSurfaceCov :=
    ((2 : ℕ) • u 0 ^ (2 - 1)) • twistSurfaceProjection 0 +
      ((2 : ℕ) • u 1 ^ (2 - 1)) • twistSurfaceProjection 1
  have hD : HasFDerivAt twistDiskRadiusSq C u := (h0.pow 2).add (h1.pow 2)
  have hC : C = twistDiskRadiusDerivative u := by
    apply ContinuousLinearMap.ext
    intro v
    simp [C,twistDiskRadiusDerivative,twistSurfaceProjection,two_mul]
  exact hD.congr_fderiv hC

theorem actual_twist_disk_graph_literal_derivative (u v : ActualSurfaceCoord) :
    fderiv ℝ actualTwistDiskGraph u v = ![v 0,v 1,2 * (u 0 * v 0 + u 1 * v 1)] := by
  let F : Fin 3 → ActualSurfaceCov := ![twistSurfaceProjection 0,twistSurfaceProjection 1,
    twistDiskRadiusDerivative u]
  have hD : HasFDerivAt actualTwistDiskGraph (ContinuousLinearMap.pi F) u := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · exact (twistSurfaceProjection 0).hasFDerivAt
    · exact (twistSurfaceProjection 1).hasFDerivAt
    · exact actual_twist_disk_radius_has_true_fderiv u
  rw [hD.fderiv]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change (2 * u 0) * v 0 + (2 * u 1) * v 1 = 2 * (u 0 * v 0 + u 1 * v 1)
    ring

theorem actual_twist_disk_graph_immersed_everywhere (u : ActualSurfaceCoord) :
    Function.Injective (fderiv ℝ actualTwistDiskGraph u) := by
  intro v w h
  rw [actual_twist_disk_graph_literal_derivative,actual_twist_disk_graph_literal_derivative] at h
  funext i
  fin_cases i
  · exact congrArg (fun z : X => z 0) h
  · exact congrArg (fun z : X => z 1) h

def actualTwistDiskCovector : ActualSurfaceCoord → ActualSurfaceCov :=
  actualSurfaceCoordinatePullbackCovector actualTwistDiskGraph actualTwistContactCovector

theorem actual_twist_disk_covector_literal_on_true_tangents (u v : ActualSurfaceCoord) :
    actualTwistDiskCovector u v =
      (1 - 2 * twistDiskRadiusSq u) * (2 * (u 0 * v 0 + u 1 * v 1)) +
        (1 - twistDiskRadiusSq u) * (u 0 * v 1 - u 1 * v 0) := by
  change actualTwistContactCovector (actualTwistDiskGraph u) (fderiv ℝ actualTwistDiskGraph u v) = _
  rw [actual_twist_contact_covector_has_literal_value,actual_twist_disk_graph_literal_derivative]
  rfl

def actualTwistDiskCharacteristic (u : ActualSurfaceCoord) : ActualSurfaceCoord :=
  actualSurfaceCharacteristicVector (actualTwistDiskCovector u)

theorem actual_twist_disk_characteristic_zero_only_origin
    (u : ActualSurfaceCoord) :
    actualTwistDiskCharacteristic u = 0 ↔ u = 0 := by
  rw [actualTwistDiskCharacteristic,actual_surface_characteristic_vector_eq_zero_iff]
  constructor
  · intro hl
    have hR := actual_twist_disk_covector_literal_on_true_tangents u u
    have hJ := actual_twist_disk_covector_literal_on_true_tangents u ![-u 1,u 0]
    rw [hl,zero_apply] at hR hJ
    let hs := twistDiskRadiusSq u
    have hr : 2 * (1 - 2 * hs) * hs = 0 := by
      have h : 2 * (1 - 2 * hs) * hs = (1 - 2 * hs) * (2 * (u 0*u 0 + u 1*u 1)) +
          (1 - hs) * (u 0*u 1 - u 1*u 0) := by dsimp [hs,twistDiskRadiusSq]; ring
      exact h.trans hR.symm
    have hj : (1 - hs) * hs = 0 := by
      have h : (1 - hs) * hs = (1 - 2 * hs) * (2 * (u 0 * (-u 1) + u 1*u 0)) +
          (1 - hs) * (u 0*u 0 - u 1*(-u 1)) := by dsimp [hs,twistDiskRadiusSq]; ring
      exact h.trans hJ.symm
    have hz : hs = 0 := by
      by_contra hne
      have h1 : hs = 1 := by linarith [(mul_eq_zero.mp hj).resolve_right hne]
      rw [h1] at hr
      norm_num at hr
    have h0 : u 0 = 0 := by
      change u 0 ^ 2 + u 1 ^ 2 = 0 at hz
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 1)]) (sq_nonneg _))
    have h1 : u 1 = 0 := by
      change u 0 ^ 2 + u 1 ^ 2 = 0 at hz
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (u 0)]) (sq_nonneg _))
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    apply ContinuousLinearMap.ext
    intro v
    rw [actual_twist_disk_covector_literal_on_true_tangents]
    simp

theorem actual_twist_boundary_characteristic_is_real_rotation
    (u : ActualSurfaceCoord) (h : u ∈ actualTwistBoundary) :
    actualTwistDiskCharacteristic u = ![-2 * u 1,2 * u 0] := by
  change twistDiskRadiusSq u = 1 at h
  funext i
  fin_cases i
  · change actualTwistDiskCovector u (actualSurfaceBasis 1) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents,h]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]
  · change -actualTwistDiskCovector u (actualSurfaceBasis 0) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents,h]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]

#print axioms actual_twist_disk_true_euclidean_norm
#print axioms actual_twist_closed_disk_is_real_unit_ball
#print axioms actual_twist_boundary_is_disk_frontier
#print axioms actual_twist_origin_is_inside_disk
#print axioms actual_twist_closed_disk_compact
#print axioms actual_twist_disk_graph_smooth
#print axioms actual_twist_disk_graph_restricted_is_embedding
#print axioms actual_twist_disk_radius_has_true_fderiv
#print axioms actual_twist_disk_graph_literal_derivative
#print axioms actual_twist_disk_graph_immersed_everywhere
#print axioms actual_twist_disk_covector_literal_on_true_tangents
#print axioms actual_twist_disk_characteristic_zero_only_origin
#print axioms actual_twist_boundary_characteristic_is_real_rotation

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist

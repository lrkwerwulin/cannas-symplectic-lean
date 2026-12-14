import CannasHarness.Chapter11ActualPolynomialClosedCharacteristicLeaf
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The original p.66 footnote's literal geometric witness. The
periodic circle is the regular boundary of the genuine embedded disk.
The actual radial equation proves no local exit along its regular
characteristic trajectories and no other regular closed leaf wholly
inside. This is not a claim about an ambient Reeb orbit. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3NativeTangent Ch11ActualS3PrimitiveCoordinates
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open Filter Set Metric Topology
open scoped ContDiff

theorem actual_twist_disk_inside_iff_strict_radius (u : ActualSurfaceCoord) :
    u ∈ interior actualTwistClosedDisk ↔ twistDiskRadiusSq u < 1 := by
  let e := actualTwistDiskEuclideanCoordinates.toHomeomorph
  rw [actual_twist_closed_disk_is_real_unit_ball]
  change u ∈ interior (e ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔ _
  rw [← e.preimage_interior,interior_closedBall _ one_ne_zero]
  change actualTwistDiskEuclideanCoordinates u ∈ Metric.ball 0 1 ↔ twistDiskRadiusSq u < 1
  rw [Metric.mem_ball,dist_zero_right,← actual_twist_disk_true_euclidean_norm]
  symm
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg (actualTwistDiskEuclideanCoordinates u)) (zero_le_one' ℝ))

theorem actual_twist_characteristic_radial_derivative (u : ActualSurfaceCoord) :
    twistDiskRadiusDerivative u (actualTwistDiskCharacteristic u) =
      2 * twistDiskRadiusSq u * (1 - twistDiskRadiusSq u) := by
  let W := actualTwistDiskCharacteristic u
  have h0 : W 0 = (1 - 2 * twistDiskRadiusSq u) * (2 * u 1) + (1 - twistDiskRadiusSq u) * u 0 := by
    change actualTwistDiskCovector u (actualSurfaceBasis 1) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]
  have h1 : W 1 = -((1 - 2 * twistDiskRadiusSq u) * (2 * u 0) - (1 - twistDiskRadiusSq u) * u 1) := by
    change - actualTwistDiskCovector u (actualSurfaceBasis 0) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]
    ring
  change (2 * u 0) * W 0 + (2 * u 1) * W 1 = _
  rw [h0,h1]
  unfold twistDiskRadiusSq
  ring

theorem actual_twist_trajectory_radius_has_literal_derivative
    (c : ℝ → ActualSurfaceCoord) (t : ℝ)
    (hc : HasDerivAt c (actualTwistDiskCharacteristic (c t)) t) :
    HasDerivAt (fun q => twistDiskRadiusSq (c q))
      (2 * twistDiskRadiusSq (c t) * (1 - twistDiskRadiusSq (c t))) t :=
  ((actual_twist_disk_radius_has_true_fderiv (c t)).comp_hasDerivAt t hc).congr_deriv
    (actual_twist_characteristic_radial_derivative (c t))

theorem actual_twist_regular_characteristic_cannot_leave_boundary_locally
    (c : ℝ → ActualSurfaceCoord) (t₀ : ℝ)
    (hc : ∀ᶠ t in 𝓝 t₀, HasDerivAt c (actualTwistDiskCharacteristic (c t)) t)
    (h0 : c t₀ ∈ actualTwistBoundary) :
    ∀ᶠ t in 𝓝 t₀, c t ∈ actualTwistBoundary := by
  let s : ℝ → ℝ := fun t => twistDiskRadiusSq (c t)
  let F : ℝ → ℝ := fun t => Real.exp (2*t) * ((s t)⁻¹ - 1)
  have h0' : s t₀ = 1 := h0
  have hD : ContinuousAt s t₀ :=
    (actual_twist_trajectory_radius_has_literal_derivative c t₀ hc.self_of_nhds).continuousAt
  have hPos : ∀ᶠ t in 𝓝 t₀, 0 < s t :=
    hD.eventually (Ioi_mem_nhds (show 0 < s t₀ by rw [h0']; exact zero_lt_one))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hc.and hPos)
  have hF (t : ℝ) (ht : t ∈ Metric.ball t₀ r) : HasDerivAt F 0 t := by
    have hT := hBall ht
    have hN : s t ≠ 0 := ne_of_gt hT.2
    have hS : HasDerivAt s (2 * s t * (1 - s t)) t :=
      actual_twist_trajectory_radius_has_literal_derivative c t hT.1
    have hE : HasDerivAt (fun y : ℝ => Real.exp (2*y)) (Real.exp (2*t) * 2) t := by
      have hL : HasDerivAt (fun y : ℝ => 2*y) (2 : ℝ) t := by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul 2)
      exact (Real.hasDerivAt_exp (2*t)).comp t hL
    have hQ := hE.mul ((hS.inv hN).sub_const 1)
    refine hQ.congr_deriv ?_
    change Real.exp (2*t) * 2 * ((s t)⁻¹ - 1) +
      Real.exp (2*t) * (-(2 * s t * (1 - s t)) / (s t)^2) = 0
    field_simp [hN]
    ring
  have hF0 : F t₀ = 0 := by simp [F,h0']
  filter_upwards [Metric.ball_mem_nhds t₀ hr] with t ht
  have hConst : F t = F t₀ :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ r).isPreconnected
      (fun q hq => (hF q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (hF q hq).deriv) ht (Metric.mem_ball_self hr)
  rw [hF0] at hConst
  have hEq : (s t)⁻¹ - 1 = 0 :=
    (mul_eq_zero.1 hConst).resolve_left (Real.exp_pos _).ne'
  have hN : s t ≠ 0 := (hBall ht).2.ne'
  change s t = 1
  field_simp [hN] at hEq
  linarith

theorem actual_twist_no_second_regular_closed_leaf_wholly_inside
    (c : ℝ → ActualSurfaceCoord) (T : ℝ) (hT : 0 < T)
    (hc : ∀ t, HasDerivAt c (actualTwistDiskCharacteristic (c t)) t)
    (hInt : ∀ t, c t ∈ interior actualTwistClosedDisk)
    (hReg : ∀ t, actualTwistDiskCharacteristic (c t) ≠ 0) :
    ¬ Function.Periodic c T := by
  let s : ℝ → ℝ := fun t => twistDiskRadiusSq (c t)
  have hd (t : ℝ) : HasDerivAt s (2*s t*(1-s t)) t :=
    actual_twist_trajectory_radius_has_literal_derivative c t (hc t)
  have hpos (t : ℝ) : 0 < s t := by
    have hn : c t ≠ 0 := by
      intro h
      exact hReg t ((actual_twist_disk_characteristic_zero_only_origin _).2 h)
    change 0 < (c t 0)^2 + (c t 1)^2
    by_cases h₀ : c t 0 = 0
    · have h₁ : c t 1 ≠ 0 := by
        intro h'
        apply hn
        funext j
        fin_cases j
        · exact h₀
        · exact h'
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h₁)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h₀) (sq_nonneg _)
  have hlt (t : ℝ) : s t < 1 := (actual_twist_disk_inside_iff_strict_radius _).1 (hInt t)
  have hmono : StrictMono s := strictMono_of_deriv_pos fun t => by
    rw [(hd t).deriv]
    exact mul_pos (mul_pos (by norm_num) (hpos t)) (sub_pos.mpr (hlt t))
  intro hPeriod
  have hSame : s T = s 0 := by
    have h := hPeriod 0
    change c (0 + T) = c 0 at h
    rw [zero_add] at h
    exact congrArg twistDiskRadiusSq h
  exact (ne_of_lt (hmono hT)) hSame.symm

theorem actual_twist_graph_disk_has_literal_overtwisted_witness :
    ContDiff ℝ ∞ actualTwistContactCovector ∧
    (∀ p, actualWedgeOneTwo3 (actualTwistContactCovector p) (actualTwistContactExterior p) ≠ 0) ∧
    IsEmbedding (fun u : actualTwistClosedDisk => actualTwistDiskGraph u) ∧
    (∀ u, Function.Injective (fderiv ℝ actualTwistDiskGraph u)) ∧
    (∃! u : ActualSurfaceCoord, u ∈ interior actualTwistClosedDisk ∧ actualTwistDiskCharacteristic u = 0) ∧
    Function.Periodic (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) Real.pi ∧
    Set.range (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) =
      actualTwistDiskGraph '' frontier actualTwistClosedDisk ∧
    (∀ t, let u := actualTwistBoundaryCurve t
          let v := fderiv ℝ actualTwistDiskGraph u (actualTwistDiskCharacteristic u)
          HasDerivAt (actualTwistDiskGraph ∘ actualTwistBoundaryCurve) v t ∧ v ≠ 0 ∧
            Submodule.span ℝ {v} = (fderiv ℝ actualTwistDiskGraph u).toLinearMap.range ⊓
              (actualTwistContactCovector (actualTwistDiskGraph u)).toLinearMap.ker) := by
  refine ⟨actual_twist_contact_covector_smooth,actual_twist_contact_top_everywhere_nonzero,
    actual_twist_disk_graph_restricted_is_embedding,actual_twist_disk_graph_immersed_everywhere,
    ?_,?_,?_, actual_twist_boundary_graph_curve_regular_and_characteristic⟩
  · exact ⟨0,⟨actual_twist_origin_is_inside_disk,(actual_twist_disk_characteristic_zero_only_origin 0).2 rfl⟩,
      fun y hy => (actual_twist_disk_characteristic_zero_only_origin y).1 hy.2⟩
  · intro t
    show actualTwistDiskGraph (actualTwistBoundaryCurve (t + Real.pi)) =
      actualTwistDiskGraph (actualTwistBoundaryCurve t)
    rw [actual_twist_boundary_curve_returns_after_pi t]
  · rw [Set.range_comp,actual_twist_boundary_curve_covers_entire_circle,actual_twist_boundary_is_disk_frontier]

#print axioms actual_twist_disk_inside_iff_strict_radius
#print axioms actual_twist_characteristic_radial_derivative
#print axioms actual_twist_trajectory_radius_has_literal_derivative
#print axioms actual_twist_regular_characteristic_cannot_leave_boundary_locally
#print axioms actual_twist_no_second_regular_closed_leaf_wholly_inside
#print axioms actual_twist_graph_disk_has_literal_overtwisted_witness

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist

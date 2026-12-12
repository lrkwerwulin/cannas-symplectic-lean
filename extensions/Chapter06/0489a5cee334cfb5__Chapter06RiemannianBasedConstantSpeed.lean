import CannasHarness.Chapter06RiemannianBasedRadialDistance
import CannasHarness.Chapter06RiemannianConstantSpeedRadius

/-! Exact radial speed at every point of a genuine short competitor,
uniformly around varying base points of the given original chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
variable (B : ActualBasedNormalBall G p A q)

theorem ActualBasedNormalBall.short_competitor_stays (γ : ℝ → M)
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1) (h0 : γ 0 = (extChartAt IE p).symm q)
    (hLen : intrinsicELength G γ 0 1 < ENNReal.ofReal B.barrier) :
    MapsTo γ (Icc (0:ℝ) 1) B.inside := by
  intro t ht
  by_contra hout
  have hStart : γ 0 ∈ B.inside := by
    rw [h0,←B.point_zero]
    exact B.point_mem_inside (Metric.mem_ball_self B.radius_pos)
  obtain ⟨s,hs,hsout,hCl⟩ :=
    exists_first_exit_closed_prefix B.inside_open hγ.continuousOn_interval hStart ⟨t,ht,hout⟩
  have hC : MapsTo γ (Icc (0:ℝ) s) B.closedImage :=
    fun _ hu => B.closure_inside_subset_closed (hCl hu)
  have hB := B.boundary_log_bound (hC (show s ∈ Icc (0:ℝ) s from ⟨hs.1.le,le_rfl⟩)) hsout
  have hL := B.closed_piecewise_length_bound γ (hγ.restrict le_rfl hs.2 hs.1.le) hC
  have hL0 : B.log (γ 0) = 0 := by
    rw [h0,←B.point_zero,B.log_point (Metric.mem_closedBall_self B.radius_pos.le)]
  rw [hL0,anchorRadialNorm_zero,ENNReal.ofReal_zero,zero_add] at hL
  exact hLen.not_ge ((ENNReal.ofReal_le_ofReal hB).trans (hL.trans (intrinsicELength_mono G γ le_rfl hs.2)))

theorem ActualBasedNormalBall.constant_speed_varying_radial_norm (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : anchorRadialNorm G p q v < B.barrier)
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1)
    (h0 : γ 0 = (extChartAt IE p).symm q) (h1 : γ 1 = B.point v)
    (hV : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), intrinsicSpeed G γ t = anchorRadialNorm G p q v) :
    MapsTo γ (Icc (0:ℝ) 1) B.inside ∧
      ∀ t ∈ Icc (0:ℝ) 1, anchorRadialNorm G p q (B.log (γ t)) = t * anchorRadialNorm G p q v := by
  let r := anchorRadialNorm G p q v
  have hr : 0 ≤ r := anchorRadialNorm_nonneg G p q v
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal r := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one hV
  have hInside := B.short_competitor_stays γ hγ h0
    (hL.trans_lt ((ENNReal.ofReal_lt_ofReal_iff B.barrier_pos).2 hshort))
  refine ⟨hInside,?_⟩
  have hLog0 : B.log (γ 0) = 0 := by
    rw [h0,←B.point_zero,B.log_point (Metric.mem_closedBall_self B.radius_pos.le)]
  have hLog1 : B.log (γ 1) = v := by rw [h1,B.log_point (Metric.ball_subset_closedBall hv)]
  intro t ht
  have hV₁ : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) t)), intrinsicSpeed G γ u = r :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2) hV
  have hV₂ : ∀ᵐ u ∂(volume.restrict (Ioo t (1:ℝ))), intrinsicSpeed G γ u = r :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ht.1 le_rfl) hV
  have hLen₁ := intrinsicELength_of_ae_constant_speed G γ ht.1 hV₁
  have hLen₂ := intrinsicELength_of_ae_constant_speed G γ ht.2 hV₂
  have hLeft := B.closed_piecewise_length_bound γ (hγ.restrict le_rfl ht.2 ht.1)
    (fun _ hs => B.inside_subset_closed (hInside (Icc_subset_Icc le_rfl ht.2 hs)))
  have hRight := B.closed_piecewise_length_bound γ (hγ.restrict ht.1 le_rfl ht.2)
    (fun _ hs => B.inside_subset_closed (hInside (Icc_subset_Icc ht.1 le_rfl hs)))
  rw [hLog0,anchorRadialNorm_zero,ENNReal.ofReal_zero,zero_add,hLen₁,sub_zero] at hLeft
  rw [hLog1,hLen₂] at hRight
  have hN := anchorRadialNorm_nonneg G p q (B.log (γ t))
  have hRnn : 0 ≤ (1-t)*r := mul_nonneg (sub_nonneg.mpr ht.2) hr
  rw [← ENNReal.ofReal_add hN hRnn] at hRight
  have hu := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.1 hr)).1 hLeft
  have hl := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hN hRnn)).1 hRight
  exact le_antisymm hu (by nlinarith)

#print axioms ActualBasedNormalBall.short_competitor_stays
#print axioms ActualBasedNormalBall.constant_speed_varying_radial_norm
end CannasHarness.Smooth.Ch06RiemannianCoordinates

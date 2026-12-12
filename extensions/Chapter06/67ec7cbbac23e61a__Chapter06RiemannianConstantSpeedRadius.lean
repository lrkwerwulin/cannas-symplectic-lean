import CannasHarness.Chapter06RiemannianPiecewiseDistance

/-! A short constant-speed minimizer cannot escape the genuine normal
ball, and its exact radial norm at every time is the elapsed fraction
of its total length. Corners of piecewise-C¹ curves are measure zero. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem intrinsicELength_of_ae_constant_speed (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {a b r : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t ∂(volume.restrict (Ioo a b)), intrinsicSpeed G γ t = r) :
    intrinsicELength G γ a b = ENNReal.ofReal ((b-a)*r) := by
  unfold intrinsicELength
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hh : (fun t => ENNReal.ofReal (intrinsicSpeed G γ t)) =ᵐ[volume.restrict (Ioo a b)]
      (fun _ => ENNReal.ofReal r) := h.mono (fun _ ht => congrArg ENNReal.ofReal ht)
  rw [lintegral_congr_ae hh,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,
    ENNReal.ofReal_mul (sub_nonneg.mpr hab),mul_comm]

variable [FiniteDimensional ℝ E] [T2Space M]
variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

omit [T2Space M] in
theorem ActualNormalBall.clipped_nonneg (y : M) : 0 ≤ B.clippedRadius y := by
  classical
  by_cases h : y ∈ B.inside
  · simpa only [ActualNormalBall.clippedRadius,if_pos h,le_min_iff] using
      ⟨radialNorm_nonneg G p (B.log y),B.barrier_pos.le⟩
  · simpa only [ActualNormalBall.clippedRadius,if_neg h] using B.barrier_pos.le

/-- A strict local shortest path stays in the chosen exponential
chart, even if the competitor was not assumed to stay in any chart. -/
theorem ActualNormalBall.short_path_stays (γ : ℝ → M)
    (h : OriginalPiecewiseC1 (E := E) γ 0 1) (h0 : γ 0 = p)
    (hLen : intrinsicELength G γ 0 1 < ENNReal.ofReal B.barrier) :
    MapsTo γ (Icc (0:ℝ) 1) B.inside := by
  intro t ht
  by_contra hOut
  exact hLen.not_ge (B.escape_length_lower γ h h0 ht hOut)

/-- The normalized true radial distance is exactly linear for a
piecewise-C¹ path at almost everywhere constant speed equal to the
short endpoint's radial distance. In particular, it has no second
visit to the center after time zero unless it is constant. -/
theorem ActualNormalBall.constant_speed_radial_norm (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : radialNorm G p v < B.barrier)
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1) (h0 : γ 0 = p) (h1 : γ 1 = B.point v)
    (hV : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), intrinsicSpeed G γ t = radialNorm G p v) :
    MapsTo γ (Icc (0:ℝ) 1) B.inside ∧
      ∀ t ∈ Icc (0:ℝ) 1, radialNorm G p (B.log (γ t)) = t * radialNorm G p v := by
  let r := radialNorm G p v
  have hr : 0 ≤ r := radialNorm_nonneg G p v
  have hLength : intrinsicELength G γ 0 1 = ENNReal.ofReal r := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one hV
  have hInside := B.short_path_stays γ hγ h0
    (hLength.trans_lt ((ENNReal.ofReal_lt_ofReal_iff B.barrier_pos).2 hshort))
  refine ⟨hInside,?_⟩
  intro t ht
  have hV₁ : ∀ᵐ u ∂(volume.restrict (Ioo (0:ℝ) t)), intrinsicSpeed G γ u = r :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl ht.2) hV
  have hV₂ : ∀ᵐ u ∂(volume.restrict (Ioo t (1:ℝ))), intrinsicSpeed G γ u = r :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ht.1 le_rfl) hV
  have hLen₁ := intrinsicELength_of_ae_constant_speed G γ ht.1 hV₁
  have hLen₂ := intrinsicELength_of_ae_constant_speed G γ ht.2 hV₂
  have hL := B.clipped_piecewise_bound γ (hγ.restrict le_rfl ht.2 ht.1)
  have hR := B.clipped_piecewise_bound γ (hγ.restrict ht.1 le_rfl ht.2)
  rw [h0,B.clipped_center,ENNReal.ofReal_zero,zero_add,hLen₁,sub_zero] at hL
  rw [h1,B.clipped_point hv,min_eq_left hshort.le,hLen₂] at hR
  have hNonneg := B.clipped_nonneg (γ t)
  have hRnn : 0 ≤ (1-t)*r := mul_nonneg (sub_nonneg.mpr ht.2) hr
  rw [← ENNReal.ofReal_add hNonneg hRnn] at hR
  have hu := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ht.1 hr)).1 hL
  have hl := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hNonneg hRnn)).1 hR
  have hF : B.clippedRadius (γ t) = t*r := le_antisymm hu (by nlinarith)
  have hFR : B.clippedRadius (γ t) < B.barrier :=
    by rw [hF]; exact (mul_le_of_le_one_left hr ht.2).trans_lt hshort
  classical
  have hval : B.clippedRadius (γ t) = min (radialNorm G p (B.log (γ t))) B.barrier :=
    if_pos (hInside ht)
  have hRad : radialNorm G p (B.log (γ t)) < B.barrier := by
    by_contra hn
    rw [hval,min_eq_right (le_of_not_gt hn)] at hFR
    exact (lt_irrefl _) hFR
  rwa [hval,min_eq_left hRad.le] at hF

#print axioms intrinsicELength_of_ae_constant_speed
#print axioms ActualNormalBall.short_path_stays
#print axioms ActualNormalBall.constant_speed_radial_norm
end CannasHarness.Smooth.Ch06RiemannianCoordinates

import CannasHarness.Chapter06RiemannianBasedGaussEquality
import CannasHarness.Chapter06RiemannianBasedConstantSpeed
import CannasHarness.Chapter06RiemannianShortGeodesicUniqueness

/-! The true short radial geodesic is the unique constant-speed smooth
minimizer for the all-piecewise-C¹ path distance, with the moving base in one actual fixed chart. The equality case is
not an assumption about the competitor or its chart. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p} {q : E}
variable (B : ActualBasedNormalBall G p A q)

omit [T2Space M] in
theorem anchorRadialNorm_pos_of_ne_zero (G : SmoothRiemannianMetric E M) (p : M)
    {q : E} (hq : q ∈ (extChartAt IE p).target) {v : E} (hv : v ≠ 0) :
    0 < anchorRadialNorm G p q v :=
  Real.sqrt_pos.2 (chartGram_positive G p hq v hv)

theorem ActualBasedNormalBall.short_constant_speed_ray (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : anchorRadialNorm G p q v < B.barrier)
    (hγ : ContMDiffOn IR IE 1 γ (Icc (0:ℝ) 1)) (h0 : γ 0 = (extChartAt IE p).symm q) (h1 : γ 1 = B.point v)
    (hV : ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = anchorRadialNorm G p q v) :
    EqOn γ (nativeGeodesicInChart A (q,v)) (Icc (0:ℝ) 1) := by
  let T := Icc (0:ℝ) 1
  let c := extChartAt IE p
  let w : ℝ → E := B.log ∘ γ
  let r := anchorRadialNorm G p q v
  let g := chartGram G p
  let y : ℝ → E := fun s => A.exp (q,w s)
  have hV' : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), intrinsicSpeed G γ t = r :=
    (ae_restrict_mem measurableSet_Ioo).mono hV
  obtain ⟨hInside,hNorm⟩ := B.constant_speed_varying_radial_norm γ hv hshort (.segment zero_le_one hγ) h0 h1 hV'
  have hC : MapsTo γ T B.closedImage := fun _ ht => B.inside_subset_closed (hInside ht)
  obtain ⟨hW,hU,hEq⟩ := B.chart_log_on_path γ T hγ hC
  have hW0 : w 0 = 0 := by
    have hv0 : (0:E) ∈ Metric.closedBall (0:E) B.radius := by
      simpa only [Metric.mem_closedBall,dist_self] using B.radius_pos.le
    calc
      w 0 = B.log (c.symm q) := congrArg B.log h0
      _ = B.log (B.point 0) := congrArg B.log B.point_zero.symm
      _ = 0 := B.log_point hv0
  have hv' := Metric.ball_subset_closedBall hv
  have hW1 : w 1 = v := (congrArg B.log h1).trans (B.log_point hv')
  have hRay : ∀ s ∈ T, w s = s • v := by
    by_cases hv0 : v = 0
    · intro s hs
      have hr0 : r = 0 := by simp [r,hv0]
      have hN := hNorm s hs
      change anchorRadialNorm G p q (w s) = s*r at hN
      rw [hr0,mul_zero] at hN
      have hw0 : w s = 0 := by
        by_contra h
        exact (anchorRadialNorm_pos_of_ne_zero G p B.base_target h).ne' hN
      rw [hv0,smul_zero,hw0]
    · have hr : 0 < r := anchorRadialNorm_pos_of_ne_zero G p B.base_target hv0
      have hY : ContDiffOn ℝ 1 y T :=
        (A.exp_smooth.of_le (by simp)).comp (contDiffOn_const.prodMk hW) hU
      have hYt : MapsTo y T c.target := fun s hs =>
        A.unitPhase_stays (hU s hs) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
      have hγy : EqOn γ (c.symm ∘ y) T := hEq
      have hD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
          ∃ u : E, HasDerivAt w u s ∧ s • u = w s := by
        let u := derivWithin w T s
        let z : E × E := (q,w s)
        let L := fderiv ℝ A.exp z (0,u)
        have hsT : s ∈ T := mem_Icc_of_Ioo hs
        have hu : HasDerivAt w u s :=
          ((hW.differentiableOn (by simp) s hsT).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have ha : anchorRadialNorm G p q (w s) = s*r := hNorm s hsT
        have ha' : 0 < anchorRadialNorm G p q (w s) := by rw [ha]; exact mul_pos hs.1 hr
        have hn : w s ≠ 0 := by
          intro h
          rw [h,anchorRadialNorm_zero] at ha'
          exact (lt_irrefl _) ha'
        have hLocal : (anchorRadialNorm G p q ∘ w) =ᶠ[𝓝 s] (fun u : ℝ => u*r) := by
          filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using hNorm u hu
        have hr' : HasDerivAt (fun u : ℝ => u*r) r s := by
          simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const r
        have hDiv := (anchorRadialNorm_hasDerivAt G p q B.base_target hu hn).unique (hr'.congr_of_eventuallyEq hLocal)
        have hPair : g q (w s) u = (s*r)*r := by
          simpa only [ha,mul_comm r (s*r)] using (div_eq_iff ha'.ne').1 hDiv
        have hz : z ∈ A.unitDomain := hU s hsT
        have hW2 : HasDerivAt (fun s => (q,w s)) (0,u) s := (hasDerivAt_const s q).prodMk hu
        have hd := (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)
        have hYDer := hd.hasFDerivAt.comp_hasDerivAt s hW2
        change HasDerivAt y L s at hYDer
        have hSpeed := intrinsicSpeed_of_chart_at_interior G p γ y hs hY hYt hγy
        change intrinsicSpeed G γ s = Real.sqrt (g (y s) (derivWithin y T s) (derivWithin y T s)) at hSpeed
        rw [hV s hs,hYDer.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hsT)] at hSpeed
        exact ⟨u,hu,B.gauss_saturation_fiber (B.log_mem_closed (hC hsT)) ha hPair hSpeed.symm⟩
      intro s hs
      have he := ray_of_euler_ode_on_unit (w := w) hW.continuousOn hD hW0 s hs
      rwa [hW1] at he
  intro s hs
  have hz : (q,v) ∈ A.unitDomain := B.closed_unit v hv'
  have hScale : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
  calc
    γ s = B.point (w s) := (B.point_log (hC hs)).symm
    _ = B.point (s • v) := congrArg B.point (hRay s hs)
    _ = nativeGeodesicInChart A (q,v) s := by
      change c.symm (B.e (s • v)) = c.symm (A.position (s,(q,v)))
      apply congrArg c.symm
      rw [B.apply_eq]
      exact A.exp_scale hz hScale

/-- Any C¹ constant-speed minimizer of the original all-path distance
coincides on the entire interval with the genuine radial geodesic.
This applies in particular to every minimizing constant-speed geodesic. -/
theorem ActualBasedNormalBall.unique_constant_speed_minimizer (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : anchorRadialNorm G p q v < B.barrier)
    (hγ : ContMDiffOn IR IE 1 γ (Icc (0:ℝ) 1)) (h0 : γ 0 = (extChartAt IE p).symm q) (h1 : γ 1 = B.point v)
    (hConst : ∃ r : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = r)
    (hMin : intrinsicELength G γ 0 1 = originalPiecewiseEDist G ((extChartAt IE p).symm q) (B.point v)) :
    EqOn γ (nativeGeodesicInChart A (q,v)) (Icc (0:ℝ) 1) := by
  obtain ⟨r,hR⟩ := hConst
  have hr : 0 ≤ r := by
    rw [← hR (1/2) (by constructor <;> norm_num)]
    exact Real.sqrt_nonneg _
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal r := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one
      ((ae_restrict_mem measurableSet_Ioo).mono hR)
  rw [hL,B.short_radial_is_actual_distance hv hshort.le] at hMin
  have he : r = anchorRadialNorm G p q v :=
    le_antisymm ((ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hMin.le)
      ((ENNReal.ofReal_le_ofReal_iff hr).1 hMin.ge)
  exact B.short_constant_speed_ray γ hv hshort hγ h0 h1 (fun t ht => (hR t ht).trans he)

#print axioms ActualBasedNormalBall.short_constant_speed_ray
#print axioms ActualBasedNormalBall.unique_constant_speed_minimizer
end CannasHarness.Smooth.Ch06RiemannianCoordinates

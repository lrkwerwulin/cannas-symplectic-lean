import CannasHarness.Chapter06RiemannianConstantSpeedRadius
import CannasHarness.Chapter06RiemannianExponentialEquality
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The true short radial geodesic is the unique constant-speed smooth
minimizer for the all-piecewise-C¹ path distance. The equality case is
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

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

omit [T2Space M] [FiniteDimensional ℝ E] [IsManifold IE ∞ M] [ChartedSpace E M] [TopologicalSpace M] in
/-- A genuine vector-valued curve satisfying t v' = v has constant
direction divided by elapsed time, away from t = 0. -/
theorem ray_of_euler_ode_on_unit {w : ℝ → E}
    (hW : ContinuousOn w (Icc (0:ℝ) 1))
    (hD : ∀ s ∈ Ioo (0:ℝ) 1, ∃ u : E, HasDerivAt w u s ∧ s • u = w s)
    (hW0 : w 0 = 0) :
    ∀ s ∈ Icc (0:ℝ) 1, w s = s • w 1 := by
  let k : ℝ → E := fun s => s⁻¹ • w s
  have hDk (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt k 0 s := by
    obtain ⟨u,hu,hsu⟩ := hD s hs
    have hn : s ≠ 0 := hs.1.ne'
    have hh := (hasDerivAt_inv hn).fun_smul hu
    have hScal : s⁻¹ + (-(s^2)⁻¹)*s = 0 := by field_simp; norm_num
    have hZero : s⁻¹ • u + (-(s^2)⁻¹) • w s = 0 := by
      rw [← hsu,smul_smul,← add_smul,hScal,zero_smul]
    simpa only [hZero] using hh
  intro s hs
  rcases hs.1.eq_or_lt with hs0 | hpos
  · simpa only [← hs0,zero_smul] using hW0
  have hk : ContinuousOn k (Icc s 1) :=
    (continuousOn_id.inv₀ (fun t ht => (hpos.trans_le ht.1).ne')).smul
      (hW.mono (Icc_subset_Icc hpos.le le_rfl))
  have hKd (t : ℝ) (ht : t ∈ Ico s 1) : HasDerivWithinAt k 0 (Ici t) t :=
    (hDk t ⟨hpos.trans_le ht.1,ht.2⟩).hasDerivWithinAt
  have he := constant_of_has_deriv_right_zero hk hKd 1 (show (1:ℝ) ∈ Icc s 1 from ⟨hs.2,le_rfl⟩)
  have he' : w 1 = s⁻¹ • w s := by simpa only [k,inv_one,one_smul] using he
  have hS := congrArg (fun z : E => s • z) he'
  exact (by simpa only [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul] using hS.symm)

theorem ActualNormalBall.short_constant_speed_ray (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : radialNorm G p v < B.barrier)
    (hγ : ContMDiffOn IR IE 1 γ (Icc (0:ℝ) 1)) (h0 : γ 0 = p) (h1 : γ 1 = B.point v)
    (hV : ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = radialNorm G p v) :
    EqOn γ (nativeGeodesicInChart A (extChartAt IE p p,v)) (Icc (0:ℝ) 1) := by
  let T := Icc (0:ℝ) 1
  let c := extChartAt IE p
  let q := c p
  let w : ℝ → E := B.log ∘ γ
  let r := radialNorm G p v
  let g := chartGram G p
  let y : ℝ → E := fun s => A.exp (q,w s)
  have hV' : ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), intrinsicSpeed G γ t = r :=
    (ae_restrict_mem measurableSet_Ioo).mono hV
  obtain ⟨hInside,hNorm⟩ := B.constant_speed_radial_norm γ hv hshort (.segment zero_le_one hγ) h0 h1 hV'
  have hC : MapsTo γ T B.closedImage := fun _ ht => B.inside_subset_closed (hInside ht)
  obtain ⟨hW,hU,hEq⟩ := B.log_path γ T hγ hC
  have hW0 : w 0 = 0 := by
    have hv0 : (0:E) ∈ Metric.closedBall (0:E) B.radius := by
      simpa only [Metric.mem_closedBall,dist_self] using B.radius_pos.le
    calc
      w 0 = B.log p := congrArg B.log h0
      _ = B.log (B.point 0) := congrArg B.log B.point_zero.symm
      _ = 0 := B.log_point hv0
  have hv' := Metric.ball_subset_closedBall hv
  have hW1 : w 1 = v := (congrArg B.log h1).trans (B.log_point hv')
  have hRay : ∀ s ∈ T, w s = s • v := by
    by_cases hv0 : v = 0
    · intro s hs
      have hr0 : r = 0 := by simp [r,hv0]
      have hN := hNorm s hs
      change radialNorm G p (w s) = s*r at hN
      rw [hr0,mul_zero] at hN
      have hw0 : w s = 0 := by
        by_contra h
        exact (radialNorm_positive G p h).ne' hN
      rw [hv0,smul_zero,hw0]
    · have hr : 0 < r := radialNorm_positive G p hv0
      have hY : ContDiffOn ℝ 1 y T :=
        (A.exp_smooth.of_le (by simp)).comp (contDiffOn_const.prodMk hW) hU
      have hYt : MapsTo y T c.target := fun s hs =>
        A.unitPhase_stays (hU s hs) (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
      have hγy : EqOn γ (c.symm ∘ y) T := by
        intro s hs
        exact (c.left_inv (B.closedImage_source (hC hs))).symm.trans (congrArg c.symm (hEq hs))
      have hD (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
          ∃ u : E, HasDerivAt w u s ∧ s • u = w s := by
        let u := derivWithin w T s
        let z : E × E := (q,w s)
        let L := fderiv ℝ A.exp z (0,u)
        have hsT : s ∈ T := mem_Icc_of_Ioo hs
        have hu : HasDerivAt w u s :=
          ((hW.differentiableOn (by simp) s hsT).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have ha : radialNorm G p (w s) = s*r := hNorm s hsT
        have ha' : 0 < radialNorm G p (w s) := by rw [ha]; exact mul_pos hs.1 hr
        have hn : w s ≠ 0 := by
          intro h
          rw [h,radialNorm_zero] at ha'
          exact (lt_irrefl _) ha'
        have hLocal : (radialNorm G p ∘ w) =ᶠ[𝓝 s] (fun u : ℝ => u*r) := by
          filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu using hNorm u hu
        have hr' : HasDerivAt (fun u : ℝ => u*r) r s := by
          simpa only [id_eq,one_mul] using (hasDerivAt_id s).mul_const r
        have hDiv := (radialNorm_hasDerivAt G p hu hn).unique (hr'.congr_of_eventuallyEq hLocal)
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
theorem ActualNormalBall.unique_constant_speed_minimizer (γ : ℝ → M)
    {v : E} (hv : v ∈ Metric.ball (0:E) B.radius) (hshort : radialNorm G p v < B.barrier)
    (hγ : ContMDiffOn IR IE 1 γ (Icc (0:ℝ) 1)) (h0 : γ 0 = p) (h1 : γ 1 = B.point v)
    (hConst : ∃ r : ℝ, ∀ t ∈ Ioo (0:ℝ) 1, intrinsicSpeed G γ t = r)
    (hMin : intrinsicELength G γ 0 1 = originalPiecewiseEDist G p (B.point v)) :
    EqOn γ (nativeGeodesicInChart A (extChartAt IE p p,v)) (Icc (0:ℝ) 1) := by
  obtain ⟨r,hR⟩ := hConst
  have hr : 0 ≤ r := by
    rw [← hR (1/2) (by constructor <;> norm_num)]
    exact Real.sqrt_nonneg _
  have hL : intrinsicELength G γ 0 1 = ENNReal.ofReal r := by
    simpa only [sub_zero,one_mul] using intrinsicELength_of_ae_constant_speed G γ zero_le_one
      ((ae_restrict_mem measurableSet_Ioo).mono hR)
  rw [hL,B.radial_edist_eq hv hshort.le] at hMin
  have he : r = radialNorm G p v :=
    le_antisymm ((ENNReal.ofReal_le_ofReal_iff (radialNorm_nonneg G p v)).1 hMin.le)
      ((ENNReal.ofReal_le_ofReal_iff hr).1 hMin.ge)
  exact B.short_constant_speed_ray γ hv hshort hγ h0 h1 (fun t ht => (hR t ht).trans he)

#print axioms ray_of_euler_ode_on_unit
#print axioms ActualNormalBall.short_constant_speed_ray
#print axioms ActualNormalBall.unique_constant_speed_minimizer
end CannasHarness.Smooth.Ch06RiemannianCoordinates

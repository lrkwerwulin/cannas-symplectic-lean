import CannasHarness.Chapter06RiemannianRadialSpeedBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual Riemannian length on closed intervals for curves in a fixed
normal coordinate chart. No supplied shortest path or radial bound. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxSynthPendingDepth 5
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {U : Set E} {g : E → Gram E} {x : E}

omit [FiniteDimensional ℝ E] in
def chartPathLength (g : E → Gram E) (q : ℝ → E) (a b : ℝ) :=
  ∫ s in a..b, Real.sqrt (g (q s) (derivWithin q (Icc a b) s) (derivWithin q (Icc a b) s))

/-- Actual integrated radial bound on any C¹ lift inside the actual
exponential domain; the lift may pass through the center. -/
theorem SprayFlowGerm.radial_length_comparison (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) (q : E) (v : ℝ → E) {a b : ℝ} (hab : a < b)
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hZ : ∀ s ∈ Icc a b, (q,v s) ∈ A.unitDomain) :
    Real.sqrt (g q (v b) (v b)) - Real.sqrt (g q (v a) (v a)) ≤
      chartPathLength g (fun s => A.exp (q,v s)) a b := by
  let T := Icc a b
  let W : ℝ → E × E := fun s => (q,v s)
  let y : ℝ → E := A.exp ∘ W
  let D : ℝ → E := fun s => derivWithin v T s
  let Y : ℝ → E := fun s => fderiv ℝ A.exp (W s) (0,D s)
  let L : ℝ → ℝ := fun s => Real.sqrt (g (y s) (Y s) (Y s))
  have hu : UniqueDiffOn ℝ T := uniqueDiffOn_Icc hab
  have hsA : a ∈ T := ⟨le_rfl,hab.le⟩
  have hsB : b ∈ T := ⟨hab.le,le_rfl⟩
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hq : q ∈ U := by simpa only [A.unitPhase_initial (hZ a hsA)] using A.unitPhase_stays (hZ a hsA) h0
  have hyU : MapsTo y T U := fun _ hs => A.unitPhase_stays (hZ _ hs) h1
  have hvC : ContinuousOn v T := hv.continuousOn
  have hWC : ContinuousOn W T := continuousOn_const.prodMk hvC
  have hyC : ContinuousOn y T := A.exp_smooth.continuousOn.comp hWC hZ
  have hDC : ContinuousOn D T := hv.continuousOn_derivWithin hu le_rfl
  have hY1 : ContinuousOn (fun s => fderiv ℝ A.exp (W s)) T :=
    (A.exp_smooth.continuousOn_fderiv_of_isOpen A.unitDomain_open (by simp)).comp hWC hZ
  have hY2 : ContinuousOn (fun s : ℝ => ((0:E),D s)) T := continuousOn_const.prodMk hDC
  have hYC : ContinuousOn Y T := hY1.clm_apply hY2
  have hgY : ContinuousOn (fun s => g (y s)) T := h.smooth.continuousOn.comp hyC hyU
  have hMetricC : ContinuousOn (fun s => g (y s) (Y s) (Y s)) T :=
    (hgY.clm_apply hYC).clm_apply hYC
  have hLC : ContinuousOn L T := Real.continuous_sqrt.continuousOn.comp hMetricC (mapsTo_univ _ _)
  have hLI : IntervalIntegrable L volume a b := hLC.intervalIntegrable_of_Icc hab.le
  have hD (s : ℝ) (hs : s ∈ T) : HasDerivWithinAt v (D s) T s :=
    ((hv.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hYa (s : ℝ) (hs : s ∈ T) : HasDerivWithinAt y (Y s) T s := by
    have hω : HasDerivWithinAt W (0,D s) T s := (hasDerivWithinAt_const s T q).prodMk (hD s hs)
    have hf := (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds (hZ s hs))).differentiableAt (by simp)
    exact hf.hasFDerivAt.comp_hasDerivWithinAt s hω
  have hLen : chartPathLength g (fun s => A.exp (q,v s)) a b = ∫ s in a..b, L s := by
    unfold chartPathLength
    apply intervalIntegral.integral_congr
    intro s hs
    have hst : s ∈ T := by simpa only [T,uIcc_of_le hab.le] using hs
    have hDer := (hYa s hst).derivWithin (hu s hst)
    change Real.sqrt (g (y s) (derivWithin y T s) (derivWithin y T s)) = L s
    rw [hDer]
  rw [hLen]
  let H : ℝ → ℝ → ℝ := fun δ s => Real.sqrt (g q (v s) (v s)+δ^2)
  let J : ℝ → ℝ → ℝ := fun δ s => g q (v s) (D s) / H δ s
  have hNI : ∀ s ∈ T, 0 ≤ g q (v s) (v s) := fun s _ => chartGram_nonneg h hq (v s)
  have hVg : ContinuousOn (fun s => g q (v s)) T := (g q).continuous.continuousOn.comp hvC (mapsTo_univ _ _)
  have hHC (δ : ℝ) : ContinuousOn (H δ) T :=
    Real.continuous_sqrt.continuousOn.comp ((hVg.clm_apply hvC).add continuousOn_const) (mapsTo_univ _ _)
  have hBd (δ : ℝ) (hδ : 0 < δ) :
      H δ b - H δ a ≤ ∫ s in a..b, L s := by
    have hJC : ContinuousOn (J δ) T :=
      (hVg.clm_apply hDC).div (hHC δ)
        (fun s hs => (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hNI s hs) (sq_pos_of_pos hδ))).ne')
    have hJI : IntervalIntegrable (J δ) volume a b := hJC.intervalIntegrable_of_Icc hab.le
    have hR (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt (H δ) (J δ s) s :=
      regularized_radial_deriv h hq ((hD s (mem_Icc_of_Ioo hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hδ
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hHC δ) hR hJI]
    apply intervalIntegral.integral_mono_on hab.le hJI hLI
    intro s hs
    exact (le_abs_self _).trans (A.regularized_radial_speed_bound h (hZ s hs) (D s) hδ)
  have hJoin (s : ℝ) : Continuous (fun δ : ℝ => H δ s) :=
    Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))
  have hC : ContinuousAt (fun δ : ℝ => H δ b - H δ a) 0 :=
    ((hJoin b).sub (hJoin a)).continuousAt
  have hLim := hC.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hPos : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  have hRes := le_of_tendsto hLim (hPos.mono (fun δ hδ => hBd δ hδ))
  simpa only [H,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using hRes

/-- The actual radial geodesic has exactly its initial metric speed as
its length on [0,1], with the genuine chart path derivative. -/
theorem SprayFlowGerm.radial_curve_length (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) {z : E × E} (hz : z ∈ A.unitDomain) :
    chartPathLength g (fun s => A.position (s,z)) 0 1 = Real.sqrt (g z.1 z.2 z.2) := by
  unfold chartPathLength
  calc
    (∫ s in (0:ℝ)..1, Real.sqrt (g (A.position (s,z))
        (derivWithin (fun u => A.position (u,z)) (Icc 0 1) s)
        (derivWithin (fun u => A.position (u,z)) (Icc 0 1) s))) =
        ∫ s in (0:ℝ)..1, Real.sqrt (g z.1 z.2 z.2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
      have hT : s ∈ Ioo (-2:ℝ) 2 := ⟨by linarith [hs'.1],by linarith [hs'.2]⟩
      have hh : HasDerivAt (fun u => A.position (u,z)) (A.speed (s,z)) s :=
        (A.unitPhase_solves hz hT).fst
      change Real.sqrt (g (A.position (s,z)) (derivWithin (fun u => A.position (u,z)) (Icc 0 1) s)
        (derivWithin (fun u => A.position (u,z)) (Icc 0 1) s)) = Real.sqrt (g z.1 z.2 z.2)
      rw [hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one s hs')]
      exact congrArg Real.sqrt (A.unitPhase_energy h hz hT)
    _ = _ := by simp

/-- The actual radial curve is no longer than any C¹ curve lifting to
this exponential domain with the same endpoints and with lift starting
at the original zero. This is a local comparison, not yet a distance
statement over arbitrary paths leaving the chart. -/
theorem SprayFlowGerm.radial_minimizes_among_chart_lifts (h : IsSmoothChartMetric U g)
    (A : SprayFlowGerm U g x) (q v : E) (hz : (q,v) ∈ A.unitDomain)
    (w : ℝ → E) (hw : ContDiffOn ℝ 1 w (Icc 0 1))
    (hw0 : w 0=0) (hw1 : w 1=v) (hwZ : ∀ s ∈ Icc (0:ℝ) 1, (q,w s) ∈ A.unitDomain) :
    chartPathLength g (fun s => A.position (s,(q,v))) 0 1 ≤
      chartPathLength g (fun s => A.exp (q,w s)) 0 1 := by
  rw [A.radial_curve_length h hz]
  have hL := A.radial_length_comparison h q w zero_lt_one hw hwZ
  simpa [hw0,hw1] using hL

#print axioms SprayFlowGerm.radial_length_comparison
#print axioms SprayFlowGerm.radial_curve_length
#print axioms SprayFlowGerm.radial_minimizes_among_chart_lifts
end CannasHarness.Smooth.Ch06RiemannianCoordinates

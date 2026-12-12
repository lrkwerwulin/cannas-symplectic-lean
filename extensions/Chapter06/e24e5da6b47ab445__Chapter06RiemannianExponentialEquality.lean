import CannasHarness.Chapter06RiemannianActualNormalBall
import CannasHarness.Chapter06RiemannianRadialSpeedBound

/-! The equality mechanism in the actual Gauss lemma: differentiating
the genuine inverse gives injectivity, and the positive transverse
quadratic term must vanish when the radial bound is saturated. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)

variable {G : SmoothRiemannianMetric E M} {p : M} {A : ActualChartSprayGerm G p}
variable (B : ActualNormalBall G p A)

omit [T2Space M] in
theorem ActualNormalBall.point_log {y : M} (hy : y ∈ B.closedImage) :
    B.point (B.log y) = y := by
  obtain ⟨v,hv,rfl⟩ := hy
  rw [B.log_point hv]

omit [T2Space M] in
theorem ActualNormalBall.log_mem_closed {y : M} (hy : y ∈ B.closedImage) :
    B.log y ∈ Metric.closedBall (0:E) B.radius := by
  obtain ⟨v,hv,rfl⟩ := hy
  simpa only [B.log_point hv] using hv

omit [T2Space M] in
/-- On the actual compact ball the derivative of the fixed-base
exponential in the fiber direction is injective. -/
theorem ActualNormalBall.exp_fiber_deriv_injective {v : E} (hv : v ∈ Metric.closedBall (0:E) B.radius) :
    Function.Injective (fun w : E => fderiv ℝ A.exp (extChartAt IE p p,v) (0,w)) := by
  let q := extChartAt IE p p
  let K : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
  let L := fderiv ℝ A.exp (q,v)
  have hz : (q,v) ∈ A.unitDomain := B.closed_unit v hv
  have hA := (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds hz)).differentiableAt (by simp)
  have hJ : HasFDerivAt (fun w : E => (q,w)) K v :=
    (hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)
  have hF : HasFDerivAt B.e (L.comp K) v := by
    rw [B.apply_eq]
    exact hA.hasFDerivAt.comp v hJ
  obtain ⟨N,hNo,hN,hNC⟩ := B.smoothLogOn
  have hNv : B.e v ∈ N := hN ⟨v,hv,rfl⟩
  have hI := ((hNC.contDiffAt (hNo.mem_nhds hNv)).differentiableAt (by simp)).hasFDerivAt
  have hC := hI.comp v hF
  have hId : B.e.symm ∘ B.e =ᶠ[𝓝 v] id := by
    filter_upwards [B.e.open_source.mem_nhds (B.closed_source hv)] with w hw using B.e.left_inv hw
  have hLin := hC.unique ((hasFDerivAt_id v).congr_of_eventuallyEq hId)
  have hm (u : E) : fderiv ℝ B.e.symm (B.e v) (L (0,u)) = u :=
    congrArg (fun F : E →L[ℝ] E => F u) hLin
  intro u w huw
  exact (hm u).symm.trans ((congrArg (fderiv ℝ B.e.symm (B.e v)) huw).trans (hm w))

/-- The derivative of the unregularized radial norm away from the
center, with exactly the original positive metric. -/
theorem radialNorm_hasDerivAt (G : SmoothRiemannianMetric E M) (p : M)
    {w : ℝ → E} {u : E} {t : ℝ} (hw : HasDerivAt w u t) (hwt : w t ≠ 0) :
    HasDerivAt (radialNorm G p ∘ w)
      (chartGram G p (extChartAt IE p p) (w t) u / radialNorm G p (w t)) t := by
  let q := extChartAt IE p p
  let b := chartGram G p q
  have hq : q ∈ (extChartAt IE p).target := (extChartAt IE p).map_source (mem_extChartAt_source p)
  let h := actual_chart_metric G p
  let m := b (w t) u
  let a := b (w t) (w t)
  have ha : 0 < a := h.positive q hq (w t) hwt
  have h₁ : HasDerivAt (fun s => b (w s)) (b u) t := b.hasFDerivAt.comp_hasDerivAt t hw
  have h₂ : HasDerivAt (fun s => b (w s) (w s)) (2*m) t := by
    have he := h₁.clm_apply hw
    have hsymm := h.symmetric q hq u (w t)
    rwa [show b u (w t) = b (w t) u from hsymm,← two_mul] at he
  have h₃ := (Real.hasDerivAt_sqrt ha.ne').comp t h₂
  have hc : (1 / (2 * Real.sqrt a)) * (2*m) = m / Real.sqrt a := by
    have hs := (Real.sqrt_pos.2 ha).ne'
    field_simp
  rw [hc] at h₃
  exact h₃

/-- Exact positive-metric rigidity at saturation; both vectors are
transported by the genuine exponential differential. -/
theorem ActualNormalBall.gauss_saturation_fiber {v u : E} {t r : ℝ}
    (hv : v ∈ Metric.closedBall (0:E) B.radius)
    (hrad : radialNorm G p v = t*r)
    (hpair : chartGram G p (extChartAt IE p p) v u = (t*r)*r)
    (hspd : let z := (extChartAt IE p p,v)
      let L := fderiv ℝ A.exp z (0,u)
      Real.sqrt (chartGram G p (A.exp z) L L) = r) :
    t • u = v := by
  let q := extChartAt IE p p
  let g := chartGram G p
  let z : E × E := (q,v)
  let Y := A.exp z
  let L : E →L[ℝ] E := (fderiv ℝ A.exp z).comp
    ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E))
  let h := actual_chart_metric G p
  have hz : z ∈ A.unitDomain := B.closed_unit v hv
  have hq : q ∈ (extChartAt IE p).target := (extChartAt IE p).map_source (mem_extChartAt_source p)
  have hY : Y ∈ (extChartAt IE p).target :=
    A.unitPhase_stays hz (show (1:ℝ) ∈ Ioo (-2:ℝ) 2 by constructor <;> norm_num)
  have hwu : g Y (L v) (L u) = (t*r)*r := (A.gauss_lemma h hz u).trans hpair
  have huv : g Y (L u) (L v) = (t*r)*r := (h.symmetric Y hY (L u) (L v)).trans hwu
  have hva : g q v v = (t*r)^2 := by
    have hn := Real.sq_sqrt (chartGram_nonneg h hq v)
    change (radialNorm G p v)^2 = g q v v at hn
    rwa [hrad,eq_comm] at hn
  have hvv : g Y (L v) (L v) = (t*r)^2 := (A.gauss_lemma h hz v).trans hva
  have huu : g Y (L u) (L u) = r^2 := by
    have hn := (Real.sq_sqrt (chartGram_nonneg h hY (L u))).symm
    change Real.sqrt (g Y (L u) (L u)) = r at hspd
    rwa [hspd] at hn
  let W := t • L u - L v
  have hZero : g Y W W = 0 := by
    dsimp only [W]
    simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,hwu,huv,hvv,huu]
    ring
  have he : W = 0 := by
    by_contra hw
    exact (h.positive Y hY W hw).ne' hZero
  apply B.exp_fiber_deriv_injective hv
  change L (t • u) = L v
  rw [map_smul]
  exact sub_eq_zero.mp he

#print axioms ActualNormalBall.exp_fiber_deriv_injective
#print axioms radialNorm_hasDerivAt
#print axioms ActualNormalBall.gauss_saturation_fiber
end CannasHarness.Smooth.Ch06RiemannianCoordinates

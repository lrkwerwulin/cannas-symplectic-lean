import CannasHarness.Chapter09MetricNormalProjector
import CannasHarness.Chapter09NormalChartData
import CannasHarness.Chapter09ImmersionChartData
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09GeneralNormalChartData
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalChartData
open Ch09MetricNormalProjector
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Actual fixed-chart derivative at every point of the original patch,
not only at its center. -/
theorem D_eq_coordinate_derivative (S : ClosedSubmanifold F N E M) (p q : N)
    (hq : q∈patch S p) :
    D S p q=fderiv ℝ (Ch09ImmersionChartData.coordinate S p) ((chartAt F p) q) := by
  let a := chartAt F p
  let b := chartAt E (S.inclusion p)
  let e := frameE S p q hq
  let d := frameF S p q hq
  have ha : HasMFDerivAt IF IF a.symm (a q) d.toContinuousLinearMap := by
    have hdiff := (contMDiffAt_symm_of_mem_maximalAtlas (I := IF) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas p) (a.map_source hq.1)).mdifferentiableAt (by simp)
    apply hdiff.hasMFDerivAt.congr_mfderiv
    apply ContinuousLinearMap.ext
    intro v
    exact (chartFrame_apply p q hq.1 v).symm
  have hb : HasMFDerivAt IE IE b (S.inclusion q) e.symm.toContinuousLinearMap :=
    ((contMDiffAt_of_mem_maximalAtlas (I := IE) (n := ∞)
      (IsManifold.chart_mem_maximalAtlas (S.inclusion p)) hq.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hi : HasMFDerivAt IF IE S.inclusion (a.symm (a q))
      (show F→L[ℝ]E from mfderiv IF IE S.inclusion q) := by
    rw [a.left_inv hq.1]
    exact S.closedEmbedding.1.1.mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hb' : HasMFDerivAt IE IE b (S.inclusion (a.symm (a q))) e.symm.toContinuousLinearMap := by
    rw [a.left_inv hq.1]
    exact hb
  have h := (hb'.comp (a q) (hi.comp (a q) ha)).hasFDerivAt
  have hder : e.symm.toContinuousLinearMap.comp
      ((show F→L[ℝ]E from mfderiv IF IE S.inclusion q).comp d.toContinuousLinearMap)=D S p q := by
    rw [D_frame S p q hq]
    rfl
  exact (h.congr_fderiv hder).fderiv.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem D_smoothAt_patch (S : ClosedSubmanifold F N E M) (p q : N)
    (hq : q∈patch S p) : ContMDiffAt IF 𝓘(ℝ,F→L[ℝ]E) ∞ (D S p) q := by
  let U := Ch09ImmersionChartData.domain S p
  have hy : (chartAt F p) q∈U := by
    refine ⟨(chartAt F p).map_source hq.1,?_⟩
    change S.inclusion ((chartAt F p).symm ((chartAt F p) q))∈(chartAt E (S.inclusion p)).source
    rw [(chartAt F p).left_inv hq.1]
    exact hq.2
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Ch09ImmersionChartData.coordinate S p)) ((chartAt F p) q) :=
    ((Ch09ImmersionChartData.coordinate_smooth S p).fderiv_of_isOpen
      (Ch09ImmersionChartData.domain_open S p) (by simp)).contDiffAt
        ((Ch09ImmersionChartData.domain_open S p).mem_nhds hy)
  have hc : ContMDiffAt IF IF ∞ (chartAt F p) q :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hq.1
  apply (hd.contMDiffAt.comp q hc).congr_of_eventuallyEq
  have hn : ∀ᶠ z : N in 𝓝 q,z∈patch S p := (patch_open S p).mem_nhds hq
  exact hn.mono (fun z hz=>D_eq_coordinate_derivative S p z hz)

omit [FiniteDimensional ℝ F] in
theorem G_smoothAt_patch [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]StrongDual ℝ E) ∞ (G S g p) q := by
  let c := chartAt E (S.inclusion p)
  have hc : ContMDiffAt IE IE ∞ c (S.inclusion q) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (S.inclusion p)) hq.2
  have hg : ContDiffAt ℝ ∞ (metricFlatChart g (S.inclusion p)) (c (S.inclusion q)) :=
    (metricFlatChart_smooth g (S.inclusion p)).contDiffAt
      (c.open_target.mem_nhds (c.map_source hq.2))
  exact hg.contMDiffAt.comp q (hc.comp q S.closedEmbedding.1.1.contMDiffAt)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem D_injective_patch (S : ClosedSubmanifold F N E M) (p q : N) (hq : q∈patch S p) :
    Function.Injective (D S p q) := by
  rw [D_frame S p q hq]
  exact (frameE S p q hq).symm.injective.comp
    ((S.closedEmbedding.1.2 q).comp (frameF S p q hq).injective)

def projector (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (p q : N) : E→L[ℝ]E :=
  normalProj (G S g p q) (D S p q)

/-- A native smooth family of actual orthogonal normal projections
from arbitrary original embedded/metric data. No symplectic data. -/
theorem projector_smoothAt_patch [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p) :
    ContMDiffAt IF 𝓘(ℝ,E→L[ℝ]E) ∞ (projector S g p) q :=
  normalProj_contMDiffAt (G_smoothAt_patch S g p q hq) (D_smoothAt_patch S p q hq)
    (G_positive S g p q hq) (D_injective_patch S p q hq)

theorem projected_frame_is_normal (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p) (v : E) :
    frameE S p q hq (projector S g p q v)∈orthogonalNormalFiber S g q := by
  intro u
  have h := normalProj_normal (G S g p q) (D S p q)
    (G_positive S g p q hq) (D_injective_patch S p q hq) v ((frameF S p q hq).symm u)
  change G S g p q (projector S g p q v) (D S p q ((frameF S p q hq).symm u))=0 at h
  rw [G,metricFlatChart_frame g (S.inclusion p) (S.inclusion q) hq.2] at h
  change (g.metric (S.inclusion q)).bilinear (frameE S p q hq (projector S g p q v))
    (frameE S p q hq (D S p q ((frameF S p q hq).symm u)))=0 at h
  rw [D_frame_apply S p q hq,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

omit [FiniteDimensional ℝ F] in
theorem projector_fixes_native_normal (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (p q : N) (hq : q∈patch S p)
    (v : orthogonalNormalFiber S g q) :
    projector S g p q ((frameE S p q hq).symm v.1)=(frameE S p q hq).symm v.1 := by
  apply normalProj_of_normal
  intro u
  rw [G,metricFlatChart_frame g (S.inclusion p) (S.inclusion q) hq.2]
  change (g.metric (S.inclusion q)).bilinear
    (frameE S p q hq ((frameE S p q hq).symm v.1)) (frameE S p q hq (D S p q u))=0
  rw [ContinuousLinearEquiv.apply_symm_apply,D_frame_apply S p q hq]
  exact v.2 ((frameF S p q hq) u)

#print axioms D_eq_coordinate_derivative
#print axioms D_smoothAt_patch
#print axioms G_smoothAt_patch
#print axioms D_injective_patch
#print axioms projector_smoothAt_patch
#print axioms projected_frame_is_normal
#print axioms projector_fixes_native_normal
end CannasHarness.Smooth.Ch09GeneralNormalChartData

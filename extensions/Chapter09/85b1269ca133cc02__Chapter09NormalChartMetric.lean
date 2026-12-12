import CannasHarness.Chapter09NativeNormalFiber
import CannasHarness.Chapter13NativeMetricOperator
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalChartMetric
open Ch13NativeMetricOperator
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- The genuine inverse-chart tangent frame. -/
def chartFrame (p q : M) (hq : q∈(chartAt E p).source) : E ≃L[ℝ] E :=
  ((mdifferentiable_chart (I := IE) p).mfderiv hq).symm

omit [FiniteDimensional ℝ E] in
theorem chartFrame_apply (p q : M) (hq : q∈(chartAt E p).source) (v : E) :
    chartFrame p q hq v=mfderiv IE IE (chartAt E p).symm ((chartAt E p) q) v := rfl

/-- Continuous metric flat in a genuine chart, reconstructed from the
original smooth-metric tests, not assumed smooth as an extra premise. -/
def metricFlatChart (g : SmoothRiemannianMetric E M) (p : M) (y : E) :
    E →L[ℝ] StrongDual ℝ E :=
  let S : E →L[ℝ] E := mfderiv IE IE (chartAt E p).symm y
  let b : LinearMap.BilinForm ℝ E :=
    (g.metric ((chartAt E p).symm y)).bilinear.compl₁₂ S.toLinearMap S.toLinearMap
  (((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).toLinearMap).comp b).toContinuousLinearMap

theorem metricFlatChart_apply (g : SmoothRiemannianMetric E M) (p : M) (y u v : E) :
    metricFlatChart g p y u v=
      (g.metric ((chartAt E p).symm y)).bilinear
        (mfderiv IE IE (chartAt E p).symm y u) (mfderiv IE IE (chartAt E p).symm y v) := rfl

theorem metricFlatChart_frame (g : SmoothRiemannianMetric E M) (p q : M)
    (hq : q∈(chartAt E p).source) (u v : E) :
    metricFlatChart g p ((chartAt E p) q) u v=
      (g.metric q).bilinear (chartFrame p q hq u) (chartFrame p q hq v) := by
  rw [metricFlatChart_apply,(chartAt E p).left_inv hq,chartFrame_apply,chartFrame_apply]
  rfl

theorem metricFlatChart_positive (g : SmoothRiemannianMetric E M) (p q : M)
    (hq : q∈(chartAt E p).source) (u : E) (hu : u≠0) :
    0<metricFlatChart g p ((chartAt E p) q) u u := by
  rw [metricFlatChart_frame g p q hq]
  apply (g.metric q).positive
  intro hz
  apply hu
  exact (chartFrame p q hq).injective (hz.trans (chartFrame p q hq).map_zero.symm)

/-- This is the only point where Hausdorff is needed: the original
global metric test fields must localize through genuine chart cutoffs. -/
theorem metricFlatChart_smooth [T2Space M] (g : SmoothRiemannianMetric E M) (p : M) :
    ContDiffOn ℝ ∞ (metricFlatChart g p) (chartAt E p).target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact metricChartEval_smooth g p u v

omit [FiniteDimensional ℝ E] in
theorem twoFormChart_frame (w : Form E M 2) (p q : M)
    (hq : q∈(chartAt E p).source) (u v : E) :
    w.inChart p ((chartAt E p) q) ![u,v]=
      w q ![chartFrame p q hq u,chartFrame p q hq v] := by
  change w ((chartAt E p).symm ((chartAt E p) q))
    (fun j : Fin 2 => (mfderiv IE IE (chartAt E p).symm ((chartAt E p) q))
      ((![u,v] : Fin 2 → E) j))=_
  rw [(chartAt E p).left_inv hq]
  apply congrArg (w q)
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] in
theorem chartFrame_symmL (p q : M) (hq : q∈(chartAt E p).source) :
    (show E →L[ℝ] E from (trivializationAt E (TangentSpace IE) p).symmL ℝ q)=
      (chartFrame p q hq).toContinuousLinearMap := by
  have h : (show E →L[ℝ] E from (trivializationAt E (TangentSpace IE) p).symmL ℝ q)=
      mfderiv IE IE (chartAt E p).symm ((chartAt E p) q) := by
    simpa only [extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.comp_id,Function.id_comp]
      using (TangentBundle.symmL_trivializationAt (I := IE) hq)
  ext v
  exact (congrArg (fun A : E →L[ℝ] E => A v) h).trans (chartFrame_apply p q hq v).symm

#print axioms metricFlatChart_apply
#print axioms metricFlatChart_positive
#print axioms metricFlatChart_smooth
#print axioms twoFormChart_frame
#print axioms chartFrame_symmL
end CannasHarness.Smooth.Ch09NormalChartMetric

import CannasHarness.Chapter09NormalChartMetric
import CannasHarness.Chapter09NormalNativeSolver
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalChartData
open Ch09NativeNormalFiber Ch09NormalChartMetric Ch09NormalNativeSolver Ch09NormalCoordinateSolver
open Ch13RawTwoFormPairing
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def patch (S : ClosedSubmanifold F N E M) (q₀ : N) : Set N :=
  (chartAt F q₀).source ∩ S.inclusion ⁻¹' (chartAt E (S.inclusion q₀)).source

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem patch_open (S : ClosedSubmanifold F N E M) (q₀ : N) : IsOpen (patch S q₀) :=
  (chartAt F q₀).open_source.inter
    ((chartAt E (S.inclusion q₀)).open_source.preimage S.closedEmbedding.1.1.continuous)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem patch_center (S : ClosedSubmanifold F N E M) (q₀ : N) : q₀∈patch S q₀ :=
  ⟨mem_chart_source F q₀,mem_chart_source E (S.inclusion q₀)⟩

def frameE (S : ClosedSubmanifold F N E M) (q₀ q : N) (hq : q∈patch S q₀) : E ≃L[ℝ] E :=
  chartFrame (S.inclusion q₀) (S.inclusion q) hq.2

def frameF (S : ClosedSubmanifold F N E M) (q₀ q : N) (hq : q∈patch S q₀) : F ≃L[ℝ] F :=
  chartFrame q₀ q hq.1

def D (S : ClosedSubmanifold F N E M) (q₀ q : N) : F →L[ℝ] E :=
  inTangentCoordinates IF IE id S.inclusion (mfderiv IF IE S.inclusion) q₀ q

def W (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (q₀ q : N) : TwoForm E :=
  w.form.inChart (S.inclusion q₀) ((chartAt E (S.inclusion q₀)) (S.inclusion q))

def G (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M) (q₀ q : N) :
    E →L[ℝ] StrongDual ℝ E :=
  metricFlatChart g (S.inclusion q₀) ((chartAt E (S.inclusion q₀)) (S.inclusion q))

omit [FiniteDimensional ℝ E] in
theorem chartFrame_forward (p q : M) (hq : q∈(chartAt E p).source) :
    (show E →L[ℝ] E from (trivializationAt E (TangentSpace IE) p).continuousLinearMapAt ℝ q)=
      (chartFrame p q hq).symm.toContinuousLinearMap := by
  let e := trivializationAt E (TangentSpace IE) p
  have hb : q∈e.baseSet := by simpa [e,TangentBundle.trivializationAt_baseSet] using hq
  ext v
  apply (chartFrame p q hq).injective
  have h : chartFrame p q hq
      ((show E →L[ℝ] E from e.continuousLinearMapAt ℝ q) v)=v :=
    ((congrArg (fun L : E →L[ℝ] E => L
      ((show E →L[ℝ] E from e.continuousLinearMapAt ℝ q) v)) (chartFrame_symmL p q hq)).symm).trans
      (e.symmL_continuousLinearMapAt hb v)
  exact h.trans ((chartFrame p q hq).apply_symm_apply v).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem D_frame (S : ClosedSubmanifold F N E M) (q₀ q : N) (hq : q∈patch S q₀) :
    D S q₀ q=frameA (frameE S q₀ q hq) (frameF S q₀ q hq)
      (show F →L[ℝ] E from mfderiv IF IE S.inclusion q) := by
  change (show E →L[ℝ] E from (trivializationAt E (TangentSpace IE) (S.inclusion q₀)).continuousLinearMapAt ℝ (S.inclusion q)).comp
    ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q).comp
      (show F →L[ℝ] F from (trivializationAt F (TangentSpace IF) q₀).symmL ℝ q))=_
  exact congrArg₂ (fun (P : E →L[ℝ] E) (Q : F →L[ℝ] F) =>
      P.comp ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q).comp Q))
    (chartFrame_forward (S.inclusion q₀) (S.inclusion q) hq.2) (chartFrame_symmL q₀ q hq.1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem D_frame_apply (S : ClosedSubmanifold F N E M) (q₀ q : N) (hq : q∈patch S q₀) (u : F) :
    frameE S q₀ q hq (D S q₀ q u)=mfderiv IF IE S.inclusion q (frameF S q₀ q hq u) := by
  rw [D_frame S q₀ q hq]
  exact (frameE S q₀ q hq).apply_symm_apply _

omit [FiniteDimensional ℝ F] in
theorem W_frame (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (q₀ q : N) (hq : q∈patch S q₀) :
    W S w q₀ q=(show TwoForm E from w.form (S.inclusion q)).compContinuousLinearMap
      (frameE S q₀ q hq).toContinuousLinearMap := by
  let c := chartAt E (S.inclusion q₀)
  have hf : (mfderiv IE IE c.symm (c (S.inclusion q)) : E →L[ℝ] E)=
      (frameE S q₀ q hq).toContinuousLinearMap := by
    ext v
    exact (chartFrame_apply (S.inclusion q₀) (S.inclusion q) hq.2 v).symm
  change (w.form (c.symm (c (S.inclusion q)))).compContinuousLinearMap
    (mfderiv IE IE c.symm (c (S.inclusion q)))=_
  rw [c.left_inv hq.2]
  exact congrArg (fun L : E →L[ℝ] E => (show TwoForm E from w.form (S.inclusion q)).compContinuousLinearMap L) hf

omit [FiniteDimensional ℝ F] in
theorem W_lagrangian (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (q₀ q : N) (hq : q∈patch S q₀) :
    CannasHarness.Linear.IsLagrangian (asBilinear (W S w q₀ q)) (D S q₀ q).toLinearMap.range := by
  rw [W_frame S w q₀ q hq,D_frame S q₀ q hq]
  exact frame_lagrangian (show TwoForm E from w.form (S.inclusion q))
    (frameE S q₀ q hq) (frameF S q₀ q hq) (show F →L[ℝ] E from mfderiv IF IE S.inclusion q)
    (tangentImage_lagrangian S w hLag q)

omit [FiniteDimensional ℝ F] in
theorem G_positive (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (q₀ q : N) (hq : q∈patch S q₀) (v : E) (hv : v≠0) : 0<G S g q₀ q v v :=
  metricFlatChart_positive g (S.inclusion q₀) (S.inclusion q) hq.2 v hv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem D_smoothAt_center (S : ClosedSubmanifold F N E M) (q₀ : N) :
    ContMDiffAt IF 𝓘(ℝ,F →L[ℝ] E) ∞ (D S q₀) q₀ :=
  (S.closedEmbedding.1.1.contMDiffAt).mfderiv_const (by simp)

omit [FiniteDimensional ℝ F] in
theorem W_smoothAt_center (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) (q₀ : N) :
    ContMDiffAt IF 𝓘(ℝ,TwoForm E) ∞ (W S w q₀) q₀ := by
  let p := S.inclusion q₀
  let c := chartAt E p
  have hp : p∈c.source := mem_chart_source E p
  have hc : ContMDiffAt IE IE ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hp
  have hw : ContDiffAt ℝ ∞ (w.form.inChart p) (c p) :=
    (w.isSymplectic.1 p).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  exact hw.contMDiffAt.comp q₀ (hc.comp q₀ S.closedEmbedding.1.1.contMDiffAt)

omit [FiniteDimensional ℝ F] in
theorem G_smoothAt_center [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (q₀ : N) :
    ContMDiffAt IF 𝓘(ℝ,E →L[ℝ] StrongDual ℝ E) ∞ (G S g q₀) q₀ := by
  let p := S.inclusion q₀
  let c := chartAt E p
  have hp : p∈c.source := mem_chart_source E p
  have hc : ContMDiffAt IE IE ∞ c p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hp
  have hg : ContDiffAt ℝ ∞ (metricFlatChart g p) (c p) :=
    (metricFlatChart_smooth g p).contDiffAt (c.open_target.mem_nhds (c.map_source hp))
  exact hg.contMDiffAt.comp q₀ (hc.comp q₀ S.closedEmbedding.1.1.contMDiffAt)

theorem actual_lift_smoothAt [T2Space M] (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (w : SymplecticForm E M)
    (hLag : IsLagrangianSubmanifold w S) (q₀ : N) :
    ContMDiffAt IF 𝓘(ℝ,StrongDual ℝ F →L[ℝ] E) ∞
      (fun q => lift (G S g q₀ q) (W S w q₀ q) (D S q₀ q)) q₀ :=
  lift_contMDiffAt (G_smoothAt_center S g q₀) (W_smoothAt_center S w q₀) (D_smoothAt_center S q₀)
    (G_positive S g q₀ q₀ (patch_center S q₀))
    (W_lagrangian S w hLag q₀ q₀ (patch_center S q₀)) hLag.2.symm

#print axioms D_frame
#print axioms W_lagrangian
#print axioms D_smoothAt_center
#print axioms G_smoothAt_center
#print axioms actual_lift_smoothAt
end CannasHarness.Smooth.Ch09NormalChartData

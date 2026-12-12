import CannasHarness.Chapter06PositiveQuadraticControl
import CannasHarness.Chapter09GeneralNormalTrivialization
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06NativeNormalQuadratic
open Ch09NormalChartData Ch09GeneralNormalFrames Ch09GeneralNormalTrivialization
open Ch09NormalBundleTopology Ch09NormalChartMetric Ch09NormalComplementResolver
open Ch06PositiveQuadraticControl
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE"=>𝓘(ℝ,E)
local notation "IF"=>𝓘(ℝ,F)

/-- Actual squared metric length on the ORIGINAL normal subspace of
N times native TM, with its ORIGINAL topology. -/
def lengthSq (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (n:OrthogonalNormalBundle S g):ℝ:=
  (g.metric (S.inclusion n.1.1)).bilinear (show E from n.1.2.snd) (show E from n.1.2.snd)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem lengthSq_zero (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M) (p:N):
    lengthSq S g (orthogonalNormalPoint p 0)=0:=by
  change (g.metric (S.inclusion p)).bilinear 0 0=0
  rw [map_zero]

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem lengthSq_frame (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (p:N) (n:OrthogonalNormalBundle S g) (hn:n.1.1∈patch S p):
    lengthSq S g n=G S g p n.1.1 (vectorCoordinate S g p n) (vectorCoordinate S g p n):=by
  rw [vectorCoordinate_frame S g p n hn]
  change lengthSq S g n=metricFlatChart g (S.inclusion p) ((chartAt E (S.inclusion p)) (S.inclusion n.1.1))
    ((frameE S p n.1.1 hn).symm (show E from n.1.2.snd))
    ((frameE S p n.1.1 hn).symm (show E from n.1.2.snd))
  rw [metricFlatChart_frame g (S.inclusion p) (S.inclusion n.1.1) hn.2]
  simp only [frameE,ContinuousLinearEquiv.apply_symm_apply]
  rfl

omit [FiniteDimensional ℝ F] in
/-- Continuity is genuinely proved for the old native tangent-bundle
subspace topology; raw velocity is NOT declared globally continuous. -/
theorem lengthSq_continuous (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M):
    Continuous (lengthSq S g):=by
  apply continuous_iff_continuousAt.mpr
  intro n
  let p:=n.1.1
  have hbase:Continuous (fun z:OrthogonalNormalBundle S g=>z.1.1):=
    continuous_fst.comp continuous_subtype_val
  have hG:ContinuousAt (fun z:OrthogonalNormalBundle S g=>G S g p z.1.1) n:=
    (G_smoothAt_center S g p).continuousAt.comp (f := fun z:OrthogonalNormalBundle S g=>z.1.1) (x := n) hbase.continuousAt
  have hv:ContinuousAt (vectorCoordinate S g p) n:=vectorCoordinate_continuousAt S g n
  apply ((hG.clm_apply hv).clm_apply hv).congr_of_eventuallyEq
  have hn:∀ᶠz:OrthogonalNormalBundle S g in 𝓝 n,z.1.1∈patch S p:=
    hbase.continuousAt ((patch_open S p).mem_nhds (patch_center S p))
  filter_upwards [hn] with z hz
  exact lengthSq_frame S g p z hz

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] in
theorem lengthSq_fiber_convex (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (p:N) (r:ℝ):
    Convex ℝ {v:orthogonalNormalFiber S g p | lengthSq S g (orthogonalNormalPoint p v)<r}:=by
  let b:PositiveInnerProduct E:=g.metric (S.inclusion p)
  exact (quadratic_sublevel_convex b r).linear_preimage (orthogonalNormalFiber S g p).subtype

/-- Actual metric in a fixed TRUE local normal trivialization. -/
def trivialMetric (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M) (p q:N):
    fixedNormal S g p→L[ℝ]StrongDual ℝ (fixedNormal S g p):=
  let L:=lift (fixedNormal S g p) (G S g p q) (D S p q)
  ((ContinuousLinearMap.compL ℝ (fixedNormal S g p) E ℝ).flip L).comp ((G S g p q).comp L)

omit [T2Space M] in
theorem trivialMetric_apply (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M)
    (p q:N) (hq:q∈(data S g p).domain) (u v:fixedNormal S g p):
    trivialMetric S g p q u v=(g.metric (S.inclusion q)).bilinear
      (fiberEquiv S g p (data S g p) q hq u).1 (fiberEquiv S g p (data S g p) q hq v).1:=by
  change G S g p q (lift (fixedNormal S g p) (G S g p q) (D S p q) u)
    (lift (fixedNormal S g p) (G S g p q) (D S p q) v)=_
  rw [G,metricFlatChart_frame g (S.inclusion p) (S.inclusion q) ((data S g p).domain_patch hq).2]
  rfl

theorem trivialMetric_continuousAt (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M) (p:N):
    ContinuousAt (trivialMetric S g p) p:=by
  apply continuousAt_clm_apply.mpr
  intro u
  apply continuousAt_clm_apply.mpr
  intro v
  have hG:ContinuousAt (G S g p) p:=(G_smoothAt_center S g p).continuousAt
  have hL:ContinuousAt (fun q=>lift (fixedNormal S g p) (G S g p q) (D S p q)) p:=
    (lift_smoothAt S g p (data S g p) p (data S g p).center).continuousAt
  exact (hG.clm_apply (hL.clm_apply continuousAt_const)).clm_apply (hL.clm_apply continuousAt_const)

omit [T2Space M] in
theorem trivialMetric_positive (S:ClosedSubmanifold F N E M) (g:SmoothRiemannianMetric E M) (p:N)
    (v:fixedNormal S g p) (hv:v≠0):0<trivialMetric S g p p v v:=by
  rw [trivialMetric_apply S g p p (data S g p).center]
  apply (g.metric (S.inclusion p)).positive
  intro hz
  apply hv
  apply (fiberEquiv S g p (data S g p) p (data S g p).center).injective
  apply Subtype.ext
  simpa only [map_zero,Submodule.coe_zero] using hz

#print axioms lengthSq_zero
#print axioms lengthSq_frame
#print axioms lengthSq_continuous
#print axioms lengthSq_fiber_convex
#print axioms trivialMetric_apply
#print axioms trivialMetric_continuousAt
#print axioms trivialMetric_positive
end CannasHarness.Smooth.Ch06NativeNormalQuadratic

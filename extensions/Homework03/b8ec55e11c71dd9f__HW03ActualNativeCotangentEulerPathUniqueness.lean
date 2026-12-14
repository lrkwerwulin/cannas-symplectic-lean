import CannasHarness.HW03EulerNormalizedModelPath
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

/-! Cannas HW3(3): uniqueness on the original cotangent manifold,
via the actual backwards exponential stretch. Real chart derivatives
show that the normalized native path is locally constant, and the
actual connected time axis makes it constant globally. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle ContinuousLinearMap TopologicalSpace
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.HW03ActualCotangentEuler

open CannasHarness.Chapter20NativeCotangentExtChartOverlap
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "CR" => NativeCot (E := E) (M := M)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,Fiber E)
local notation "IP" => 𝓘(ℝ,Phase E)
local notation "P" => Phase E

/-- The literal backwards stretch of the original native path. -/
def nativeEulerPathReset (p : ℝ → CR) (t : ℝ) : CR :=
  nativeEulerStretch (-t) (p t)

/-- The actual derivative of an actual Euler path in a true
cotangent chart is precisely \((0,\xi)\) at the current point. -/
theorem nativeEulerPath_chart_hasDerivAt (a : M) (p : ℝ → CR)
    (hp : ContMDiff IR IC ∞ p) (t : ℝ)
    (ht : (p t).proj ∈ (chartAt E a).source)
    (hV : mfderiv IR IC p t (1 : ℝ) = nativeCotangentEulerVector (p t)) :
    HasDerivAt (cotExtChart a ∘ p) (0,(cotExtChart a (p t)).2) t := by
  let K : CR → P := cotExtChart a
  have hK : ContMDiffAt IC IP ∞ K (p t) := nativeEulerStretch_chart_smooth a ht
  have hd : DifferentiableAt ℝ (K ∘ p) t :=
    (hK.comp t (hp t)).contDiffAt.differentiableAt (by simp)
  have hP : MDifferentiableAt IR IC p t := (hp t).mdifferentiableAt (by simp)
  have hD : (mfderiv IR IP (K ∘ p) t : ℝ →L[ℝ] P) =
      (mfderiv IC IP K (p t)).comp (mfderiv IR IC p t) :=
    mfderiv_comp t (hK.mdifferentiableAt (by simp)) hP
  have hM : (mfderiv IR IP (K ∘ p) t : ℝ →L[ℝ] P) = fderiv ℝ (K ∘ p) t :=
    mfderiv_eq_fderiv
  refine hd.hasDerivAt.congr_deriv ?_
  calc
    deriv (K ∘ p) t = mfderiv IC IP K (p t) (mfderiv IR IC p t (1 : ℝ)) :=
      congrArg (fun L : ℝ →L[ℝ] P => L 1) (hM.symm.trans hD)
    _ = mfderiv IC IP K (p t) (nativeCotangentEulerVector (p t)) :=
      congrArg (fun v : P => mfderiv IC IP K (p t) v) hV
    _ = (0,(K (p t)).2) := nativeCotangentEulerVector_in_chart a (p t) ht

/-- The actual native reset is locally constant. For each time an
open ball is chosen from the real source of the same cotangent chart,
and derivative equality is applied only on that ball. -/
theorem nativeEulerPathReset_locallyConstant (p : ℝ → CR)
    (hp : ContMDiff IR IC ∞ p)
    (hV : ∀ t : ℝ, mfderiv IR IC p t (1 : ℝ) = nativeCotangentEulerVector (p t)) :
    IsLocallyConstant (nativeEulerPathReset p) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 ?_
  intro s
  let a : M := (p s).proj
  let K := cotExtChart (E := E) a
  let q : ℝ → P := K ∘ p
  let N : ℝ → P := eulerNormalizedModelPath q
  have hs : (p s).proj ∈ (chartAt E a).source := mem_chart_source E (p s).proj
  have hProj : Continuous (fun z : CR => z.proj) :=
    FiberBundle.continuous_proj (Fiber E) (fun m : M => CotFiber (E := E) m)
  have hBase : Continuous (fun t : ℝ => (p t).proj) := hProj.comp hp.continuous
  have hN : {r : ℝ | (p r).proj ∈ (chartAt E a).source} ∈ 𝓝 s :=
    hBase.continuousAt.tendsto.eventually ((chartAt E a).open_source.mem_nhds hs)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.1 hN
  let U : Set ℝ := Metric.ball s δ
  have hU : IsOpen U := Metric.isOpen_ball
  have hsU : s ∈ U := Metric.mem_ball_self hδ
  have hConn : IsPreconnected U := (convex_ball s δ).isPreconnected
  have hDer (r : ℝ) (hr : r ∈ U) : HasDerivAt N 0 r :=
    eulerNormalizedModelPath_hasDerivAt_zero (nativeEulerPath_chart_hasDerivAt a p hp r (hsub hr) (hV r))
  have hDiff : DifferentiableOn ℝ N U :=
    fun r hr => (hDer r hr).differentiableAt.differentiableWithinAt
  have hEqDer : U.EqOn (deriv N) (deriv (fun _ : ℝ => N s)) := by
    intro r hr
    rw [(hDer r hr).deriv,deriv_const]
  have hconst : U.EqOn N (fun _ : ℝ => N s) :=
    hU.eqOn_of_deriv_eq hConn hDiff (differentiableOn_const (N s)) hEqDer hsU rfl
  filter_upwards [hU.mem_nhds hsU] with r hr
  have hr₀ : (p r).proj ∈ (chartAt E a).source := hsub hr
  have hS₀ : nativeEulerPathReset p r ∈ K.source :=
    nativeEulerStretch_chart_source a (z := nativeEulerPathReset p r) hr₀
  have hS₁ : nativeEulerPathReset p s ∈ K.source :=
    nativeEulerStretch_chart_source a (z := nativeEulerPathReset p s) hs
  apply K.injOn hS₀ hS₁
  calc
    K (nativeEulerPathReset p r) = N r := nativeEulerStretch_in_chart (-r) a (p r) hr₀
    _ = N s := hconst hr
    _ = K (nativeEulerPathReset p s) := (nativeEulerStretch_in_chart (-s) a (p s) hs).symm

/-- Any actual smooth all-real-time Euler solution is precisely the
genuine exponential stretch of its true initial cotangent point. -/
theorem nativeEulerPath_unique_all_time (p : ℝ → CR) (hp : ContMDiff IR IC ∞ p)
    (hV : ∀ t : ℝ, mfderiv IR IC p t (1 : ℝ) = nativeCotangentEulerVector (p t)) (t : ℝ) :
    p t = nativeEulerStretch t (p 0) := by
  have hLoc := nativeEulerPathReset_locallyConstant p hp hV
  have h0 : nativeEulerPathReset p 0 = p 0 := by
    simpa only [nativeEulerPathReset,neg_zero] using nativeEulerStretch_zero (p 0)
  have hReset : nativeEulerStretch (-t) (p t) = p 0 :=
    (hLoc.apply_eq_of_preconnectedSpace t 0).trans h0
  calc
    p t = nativeEulerStretch t (nativeEulerStretch (-t) (p t)) := by
      simpa only [add_neg_cancel,nativeEulerStretch_zero] using nativeEulerStretch_add t (-t) (p t)
    _ = nativeEulerStretch t (p 0) := congrArg (nativeEulerStretch t) hReset

#print axioms nativeEulerPath_chart_hasDerivAt
#print axioms nativeEulerPathReset_locallyConstant
#print axioms nativeEulerPath_unique_all_time
end CannasHarness.Smooth.HW03ActualCotangentEuler

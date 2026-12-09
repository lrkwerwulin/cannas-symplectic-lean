import CannasHarness.Chapter04SignedDistance
import CannasHarness.Chapter04ChartKinetic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Metric identification and the genuine time-one readout

HW4.3, p. 27–28 / PDF35:b007 and PDF36:b001. A positive definite
metric identifies the actual tangent and cotangent fibers. The
time-one readout of a supplied curve includes its final velocity.
This file asserts neither the existence of a geodesic solve nor
the smoothness of its time-one map or of this bundle equivalence. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch04ArcLength
open CannasHarness.Smooth.Ch04SignedDistance
open CannasHarness.Smooth.Ch04ChartKinetic

namespace CannasHarness.Smooth.Ch04MetricIdentification

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IBase" => 𝓘(ℝ, E)
local notation "TM" => TangentBundle IBase M
local notation "CM" => CotangentBundle E M

/-- Positivity and finite dimension identify a tangent with the
continuous covector used literally by the signed graph. -/
theorem metricCovector_bijective (g : RiemannianMetric E M) (x : M) :
    Function.Bijective (metricCovector g x : E → CotangentFiber E M x) := by
  let B : E →ₗ[ℝ] Module.Dual ℝ E := (g x).bilinear
  have hInj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have hp : 0 < B v v := (g x).positive v hn
    rw [hv] at hp
    simp only [LinearMap.zero_apply,lt_self_iff_false] at hp
  have hDim : Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  have hSurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp hInj
  constructor
  · intro v w h
    apply hInj
    exact congrArg (fun xi : CotangentFiber E M x ↦ xi.toLinearMap) h
  · intro xi
    obtain ⟨v,hv⟩ := hSurj xi.toLinearMap
    refine ⟨v,?_⟩
    ext w : 1
    exact DFunLike.congr_fun hv w

/-- The metric lowering map is a linear equivalence on the true fiber. -/
def metricFiberEquiv (g : RiemannianMetric E M) (x : M) : E ≃ₗ[ℝ] CotangentFiber E M x := by
  let B : LinearMap.BilinForm ℝ E := (g x).bilinear
  let L : E →ₗ[ℝ] CotangentFiber E M x := (continuousBilin B).toLinearMap
  exact LinearEquiv.ofBijective L (metricCovector_bijective g x)

theorem metricFiberEquiv_apply (g : RiemannianMetric E M) (x : M) (v : E) :
    metricFiberEquiv g x v = metricCovector g x v := rfl

/-- The actual bundle sets are equivalent over the identity on the
manifold. No differentiability claim is encoded in this equivalence. -/
def metricBundleEquiv (g : RiemannianMetric E M) : TM ≃ CM where
  toFun w := ⟨w.proj,metricFiberEquiv g w.proj w.snd⟩
  invFun q := ⟨q.proj,(metricFiberEquiv g q.proj).symm q.snd⟩
  left_inv := by
    rintro ⟨x,v⟩
    exact congrArg (fun u : E ↦ (⟨x,u⟩ : TM)) ((metricFiberEquiv g x).symm_apply_apply v)
  right_inv := by
    rintro ⟨x,xi⟩
    exact congrArg (fun q : CotangentFiber E M x ↦ (⟨x,q⟩ : CM))
      ((metricFiberEquiv g x).apply_symm_apply xi)

theorem metricBundleEquiv_apply (g : RiemannianMetric E M) (w : TM) :
    metricBundleEquiv g w = (⟨w.proj,metricCovector g w.proj w.snd⟩ : CM) := rfl

/-- Actual tangent state at the beginning of the book interval. -/
def initialTangentState (gamma : ℝ → M) : TM :=
  ⟨gamma 0,intervalVelocity (E := E) gamma 0 1 0⟩

/-- Actual terminal tangent state in the source's hint, including
the velocity omitted from its abbreviated display on the previous page. -/
def terminalTangentState (gamma : ℝ → M) : TM :=
  ⟨gamma 1,intervalVelocity (E := E) gamma 0 1 1⟩

/-- For any supplied initial-state trajectory function, this is its
genuine time-one tangent-state map, not its basepoint exponential. -/
def timeOneReadout (paths : TM → ℝ → M) (w : TM) : TM :=
  terminalTangentState (paths w)

/-- The two genuine covector endpoints agree with lowering the two
tangent states. This is a transport identity, not geodesic existence. -/
theorem metricEndpointPair_eq_lowered_states [IsManifold IBase ∞ M]
    (g : SmoothRiemannianMetric E M) (F : ConstantSpeedRealizingFamily g) (p : M × M) :
    metricEndpointPair g F p =
      (metricBundleEquiv g.metric (initialTangentState (F.path p)),
       metricBundleEquiv g.metric (terminalTangentState (F.path p))) := by
  rw [metricBundleEquiv_apply,metricBundleEquiv_apply]
  change (⟨p.1,metricCovector g.metric p.1 (intervalVelocity (E := E) (F.path p) 0 1 0)⟩,
      ⟨p.2,metricCovector g.metric p.2 (intervalVelocity (E := E) (F.path p) 0 1 1)⟩) =
    ((⟨F.path p 0,metricCovector g.metric (F.path p 0) (intervalVelocity (E := E) (F.path p) 0 1 0)⟩ : CM),
      (⟨F.path p 1,metricCovector g.metric (F.path p 1) (intervalVelocity (E := E) (F.path p) 0 1 1)⟩ : CM))
  exact Prod.ext
    (congrArg (fun x : M ↦ (⟨x,metricCovector g.metric x (intervalVelocity (E := E) (F.path p) 0 1 0)⟩ : CM))
      (F.start_at p).symm)
    (congrArg (fun x : M ↦ (⟨x,metricCovector g.metric x (intervalVelocity (E := E) (F.path p) 0 1 1)⟩ : CM))
      (F.end_at p).symm)

end CannasHarness.Smooth.Ch04MetricIdentification

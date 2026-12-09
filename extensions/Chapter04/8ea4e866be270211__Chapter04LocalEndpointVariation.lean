import CannasHarness.Chapter04ChartKinetic
import CannasHarness.Chapter04MovingVariation
import CannasHarness.Chapter04HW2
import Mathlib.Tactic.Ring

/-! # Actual intrinsic moving-endpoint derivative in one chart

The base path minimizes the native Riemannian action among fixed-endpoint
smooth competitors. No Euler–Lagrange or first-variation equality is
assumed for that base path. In a chart, any actual smooth variation may
move the endpoints. Its negative-half action has the literal initial and
terminal metric momenta with opposite signs. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter
open CannasHarness.CannasSix.Ch19
open CannasHarness.Smooth.Ch04ChartKinetic
open CannasHarness.Smooth.Ch04MovingVariation
open CannasHarness.Smooth.Ch04RegularizedAction
open CannasHarness.Smooth.Ch04HW2

namespace CannasHarness.Smooth.Ch04LocalEndpointVariation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "IBase" => 𝓘(ℝ, E)
local notation "IReal" => 𝓘(ℝ, ℝ)

/-- The actual metric derivative of the native negative-half action for
a chart-contained minimizer, along a smooth (not necessarily endpoint-zero)
coordinate variation. Lowering the two velocities uses the actual inverse
chart derivatives on both factors. -/
theorem minimizing_nativeNegativeAction_hasDerivAt_chartEndpoints
    (g : SmoothRiemannianMetric E M) (p : M)
    (gamma c : ℝ → E) {a b : ℝ} (hab : a < b)
    (hGamma : ContDiffOn ℝ ∞ gamma (Icc a b)) (hc : ContDiffOn ℝ ∞ c (Icc a b))
    (hMap : MapsTo gamma (Icc a b) (chartAt E p).target)
    (hMin : IsActionMinimizer g.metric ((chartAt E p).symm ∘ gamma) a b) :
    HasDerivAt (fun eps ↦ -intervalAction g.metric ((chartAt E p).symm ∘ vary gamma c eps) a b / 2)
      (chartMomentum g p (gamma a) (derivWithin gamma (Icc a b) a) (c a) -
        chartMomentum g p (gamma b) (derivWithin gamma (Icc a b) b) (c b)) 0 := by
  let e := chartAt E p
  let L := chartKineticEnergy g p
  have hK : ContDiffOn ℝ ∞ L (e.target ×ˢ (univ : Set E)) :=
    chartKineticEnergy_smooth g p
  have hInv : ContMDiffOn IBase IBase ∞ e.symm e.target := contMDiffOn_chart_symm
  have hCoordMin : ∀ eta : ℝ → E, ContDiffOn ℝ ∞ eta (Icc a b) →
      MapsTo eta (Icc a b) e.target → eta a = gamma a → eta b = gamma b →
      action L gamma a b ≤ action L eta a b := by
    intro eta hEta hEtaMap ha hb
    have hCompetitor : EndpointCompetitor (E := E) (e.symm ∘ gamma) a b (e.symm ∘ eta) :=
      ⟨hInv.comp hEta.contMDiffOn hEtaMap,congrArg e.symm ha,congrArg e.symm hb⟩
    calc
      _ = intervalAction g.metric (e.symm ∘ gamma) a b :=
        chartKinetic_action_eq_native g p gamma hab hGamma hMap
      _ ≤ intervalAction g.metric (e.symm ∘ eta) a b := hMin _ hCompetitor
      _ = _ := (chartKinetic_action_eq_native g p eta hab hEta hEtaMap).symm
  have hVar := minimizing_negativeHalfAction_hasDerivAt_boundary
    hab e.open_target L hK hGamma hc hMap hCoordMin
  have hNear : ∀ᶠ eps : ℝ in 𝓝 (0 : ℝ), MapsTo (vary gamma c eps) (Icc a b) e.target :=
    vary_mapsTo_eventually e.open_target hGamma.continuousOn hc.continuousOn hMap
  have hEq :
      (fun eps ↦ -intervalAction g.metric (e.symm ∘ vary gamma c eps) a b / 2) =ᶠ[𝓝 (0 : ℝ)]
        (fun eps ↦ -action L (vary gamma c eps) a b / 2) := by
    filter_upwards [hNear] with eps hVarMap
    have hVarSmooth : ContDiffOn ℝ ∞ (vary gamma c eps) (Icc a b) :=
      hGamma.add (contDiffOn_const.smul hc)
    exact congrArg (fun r : ℝ ↦ -r / 2)
      (chartKinetic_action_eq_native g p (vary gamma c eps) hab hVarSmooth hVarMap).symm
  have hNative := hVar.congr_of_eventuallyEq hEq
  let mom (t : ℝ) := chartMomentum g p (gamma t) (derivWithin gamma (Icc a b) t)
  have hMoment (t : ℝ) : velocityPartial L (phase a b gamma t) (c t) = 2 * mom t (c t) :=
    congrArg (fun B : E →L[ℝ] ℝ ↦ B (c t))
      (velocityPartial_chartKineticEnergy g p (gamma t) (derivWithin gamma (Icc a b) t))
  have hSign : (velocityPartial L (phase a b gamma a) (c a) -
      velocityPartial L (phase a b gamma b) (c b)) / 2 = mom a (c a) - mom b (c b) := by
    rw [hMoment a,hMoment b]
    ring
  rw [hSign] at hNative
  exact hNative

end CannasHarness.Smooth.Ch04LocalEndpointVariation

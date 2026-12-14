import CannasHarness.Chapter30ActualRadianFreeScalarPointRegular
import Mathlib.Topology.MetricSpace.ProperSpace

/-! One invariant true original physical buffer for all scalar directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

variable {ι M E : Type*} [Fintype ι]
local notation "Y" => (ι → ℝ)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [MulAction (BookRadianTorus ι) M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

variable [ContinuousSMul (BookRadianTorus ι) M]

/-- One common open inner band and a compact closed outer band for
the same proper μ. Every point of the outer band is actually free
and has surjective derivative for EVERY nonzero scalar component.
Analytic smoothness of the literal real-clock action is explicit. -/
theorem book_actual_radian_proper_nearby_free_scalar_regular_band
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=ι) (M:=M)))
    (μ : M → Y) (hSmooth : ContMDiff IE IY ∞ μ) (hμ : IsProperMap μ)
    (hInv : ∀ (g : BookRadianTorus ι) x, μ (g • x) = μ x)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hHam : ∀ (x : M) (a : Y) (v : E),
      Ω x (bookRadianMarkedAmbientOrbitJet (E:=E) x a) v =
        bookRadianMarkedScalarMomentJet μ a x v)
    (hΩ : ∀ (x : M) (u : E), (∀ v : E, Ω x u v = 0) → u = 0)
    {c : Y} (hFree : ∀ x : M, μ x=c → ∀ g : BookRadianTorus ι, g • x=x → g=1) :
    ∃ r > 0, IsCompact (μ ⁻¹' Metric.closedBall c (2*r)) ∧
      IsOpen (μ ⁻¹' Metric.ball c r) ∧
      (μ ⁻¹' Metric.ball c r ⊆ μ ⁻¹' Metric.closedBall c (2*r)) ∧
      (∀ (g : BookRadianTorus ι) x,
        (g • x ∈ μ ⁻¹' Metric.ball c r ↔ x ∈ μ ⁻¹' Metric.ball c r) ∧
        (g • x ∈ μ ⁻¹' Metric.closedBall c (2*r) ↔ x ∈ μ ⁻¹' Metric.closedBall c (2*r))) ∧
      (∀ x ∈ μ ⁻¹' Metric.closedBall c (2*r),
        (∀ g : BookRadianTorus ι, g • x=x → g=1) ∧
        ∀ a : Y, a≠0 →
          HasMFDerivAt IE IR (bookRadianMarkedScalarMoment μ a) x
            (bookRadianMarkedScalarMomentJet (E:=E) μ a x) ∧
          Surjective (bookRadianMarkedScalarMomentJet (E:=E) μ a x)) := by
  obtain ⟨ε,hε,hf⟩ := actual_book_proper_original_torus_nearby_fibres_free μ hμ hFree
  let r := ε/4
  have hr : 0 < r := by positivity
  have he : 2*r < ε := by dsimp [r]; linarith
  have hrr : r ≤ 2*r := by linarith
  have hNest : μ ⁻¹' Metric.ball c r ⊆ μ ⁻¹' Metric.closedBall c (2*r) :=
    fun _ hx => Metric.closedBall_subset_closedBall hrr (Metric.ball_subset_closedBall hx)
  refine ⟨r,hr,hμ.isCompact_preimage (isCompact_closedBall c (2*r)),
    Metric.isOpen_ball.preimage hμ.continuous,hNest,?_,?_⟩
  · intro g x
    change (μ (g • x) ∈ Metric.ball c r ↔ μ x ∈ Metric.ball c r) ∧
      (μ (g • x) ∈ Metric.closedBall c (2*r) ↔ μ x ∈ Metric.closedBall c (2*r))
    simp [hInv g x]
  · intro x hx
    have hb : μ x∈Metric.ball c ε := Metric.closedBall_subset_ball he hx
    have hF := hf (μ x) hb x rfl
    refine ⟨hF,fun a ha => ?_⟩
    obtain ⟨hD,_,hS⟩ :=
      book_actual_radian_free_point_scalar_moment_regular (ι:=ι) (E:=E)
        hAct μ hSmooth x hF a ha (Ω x) (hHam x a) (hΩ x)
    exact ⟨hD,hS⟩
end Cannas.ActualBookNearbyFree

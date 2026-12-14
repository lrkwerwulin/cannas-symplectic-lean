import CannasHarness.Chapter30ActualRadianNativeFullMomentJetCriterion
import CannasHarness.Chapter30ActualRadianProperFreeScalarBand

/-! Same proper and free physical band, genuinely regular for the full moment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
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
local notation "IY" => 𝓘(ℝ,ι→ℝ)
local notation "IAct" => (ModelWithCorners.prod IY IE)

variable [ContinuousSMul (BookRadianTorus ι) M]

/-- The exact witness radius from the actual scalar regularity
band works for the full native moment jet. The original open
inner and compact closed outer preimages are not replaced. -/
theorem book_actual_radian_proper_nearby_free_full_moment_regular_band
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
        HasMFDerivAt IE IY μ x (mfderiv IE IY μ x) ∧
        Surjective (mfderiv IE IY μ x : E →L[ℝ] Y)) := by
  obtain ⟨r,hr,hK,hU,hNest,hS,hx⟩ :=
    book_actual_radian_proper_nearby_free_scalar_regular_band (ι:=ι) (E:=E)
      hAct μ hSmooth hμ hInv Ω hHam hΩ hFree
  refine ⟨r,hr,hK,hU,hNest,hS,fun x hxK => ?_⟩
  obtain ⟨hFreeX,hScalarX⟩ := hx x hxK
  exact ⟨hFreeX,book_native_full_moment_jet_surjective_of_scalar_onto (E:=E)
    μ hSmooth x (fun a ha => (hScalarX a ha).2)⟩

end Cannas.ActualBookNearbyFree

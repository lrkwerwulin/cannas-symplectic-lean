import CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalUnmarkedCentralFiberLocalOrbit
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualOriginalUnmarkedCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

variable (ψ : SmoothAction (CircleProductModel N) (N → Circle) E M) (p : M)
  (Ω : SymplecticForm E M) (μ : M → CircleProductModel N →L[ℝ] ℝ)
  (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
  (hEff : ∀ g : N → Circle, (∀ q : M, ψ.action g q = q) → g = 1)
  (hToric : finrank ℝ E = 2 * Fintype.card N)
include ψ Ω hμ hω hEff hToric

/-- Literal local intersection using only the original native data. -/
theorem raw_local_fiber_intersection :
    ∃ A : Set M, IsOpen A ∧ p ∈ A ∧ (μ ⁻¹' ({μ p}:Set D★) ∩ A) = ψ.orbit p ∩ A := by
  obtain ⟨_K,_hK,_φ,_L,_χ,_hφ,_hInv,_hPrim,_hRange,⟨P⟩⟩ :=
    exists_actualOriginalUnmarkedCentralFiber_localOrbit ψ p Ω μ hμ hω hEff hToric
  refine ⟨P.window,P.window_open,P.center_mem,?_⟩
  ext q
  constructor
  · intro h
    exact ⟨(P.local_fiber_orbit q h.2).mp h.1,h.2⟩
  · intro h
    exact ⟨(P.local_fiber_orbit q h.2).mpr h.1,h.2⟩

/-- The chart in the raw fiber result is equivariant for the
unchanged original full stabilizer, not a fitted coordinate torus. -/
theorem raw_same_chart_full_stabilizer :
    ∃ (e : PartialDiffeomorph Iₘ Iₘ M E ∞) (A : Set M), IsOpen A ∧ p ∈ A ∧ A ⊆ e.source ∧
      e p = 0 ∧ e.symm 0 = p ∧ (mfderiv Iₘ Iₘ e.symm 0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E ∧
      (∀ (g : ψ.stabilizer p) (q : M), q ∈ e.source →
        ψ.action g.val q ∈ e.source ∧
          e (ψ.action g.val q) = (mfderiv Iₘ Iₘ (ψ.action g.val) p : E →L[ℝ] E) (e q)) ∧
      ∀ q ∈ A, μ q = μ p ↔ q ∈ ψ.orbit p := by
  obtain ⟨K,hK,_φ,L,χ,_hφ,hInv,_hPrim,_hRange,⟨P⟩⟩ :=
    exists_actualOriginalUnmarkedCentralFiber_localOrbit ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  refine ⟨P.chart,P.window,P.window_open,P.center_mem,P.window_in_source,P.chart_center,
    P.inverse_center,P.inverse_jet,?_,P.local_fiber_orbit⟩
  intro g q hq
  have hGroup : actualIntegerArrayMonomial (actualUnmarkedPrimitiveCharacterColumn L) (χ g) = g.val :=
    (hInv (χ g)).symm.trans (congrArg Subtype.val (χ.symm_apply_apply g))
  have h := P.chart_equivariant q hq (χ g)
  rwa [hGroup] at h

/-- No ambient compactness or convexity is used for the conditional
set equality itself. Its explicit premise is the original attained
vector fiber's preconnectedness. -/
theorem raw_global_fiber_given_preconnected
    (hc : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    μ ⁻¹' ({μ p} : Set D★) = ψ.orbit p := by
  obtain ⟨K,hK,_φ,L,_χ,_hφ,_hInv,_hPrim,_hRange,⟨P⟩⟩ :=
    exists_actualOriginalUnmarkedCentralFiber_localOrbit ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  exact actualOriginalUnmarked_centerFiber_eq_orbit_of_preconnected ψ p Ω μ hμ
    (actualUnmarkedPrimitiveCharacterColumn L) P hc

/-- The literal conditional inequalities retain the same ambient
integral columns whose primitive property is also derivable. -/
theorem raw_global_primitive_support_given_both [CompactSpace M]
    (hv : Convex ℝ (range μ)) (hc : IsPreconnected (μ ⁻¹' ({μ p} : Set D★))) :
    ∃ (K : Type) (hK : Fintype K) (a : K → N → ℤ),
      letI : Fintype K := hK
      (∀ (k : K) (m : ℤ) (v : N → ℤ), m • v = a k → IsUnit m) ∧
      ∀ (k : K) (q : M), μ q (actualUnmarkedPrimitiveAmbientVelocity a k) ≤
        μ p (actualUnmarkedPrimitiveAmbientVelocity a k) := by
  obtain ⟨K,hK,_φ,L,_hf,hs⟩ :=
    exists_actualOriginalUnmarkedPrimitive_supports_of_convexPreconnected ψ p Ω μ hμ hω hEff hToric hv hc
  letI : Fintype K := hK
  exact ⟨K,hK,actualUnmarkedPrimitiveCharacterColumn L,
    actualUnmarkedPrimitiveCharacterColumn_isUnit_of_dvd L,hs⟩

#print axioms raw_local_fiber_intersection
#print axioms raw_same_chart_full_stabilizer
#print axioms raw_global_fiber_given_preconnected
#print axioms raw_global_primitive_support_given_both
end CannasHarness.RawActualOriginalUnmarkedCentralFiberLocalOrbit

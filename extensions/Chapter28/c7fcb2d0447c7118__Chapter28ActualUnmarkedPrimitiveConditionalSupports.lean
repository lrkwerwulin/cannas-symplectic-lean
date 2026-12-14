import CannasHarness.Chapter28ActualOriginalUnmarkedCentralFiberLocalOrbit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualOriginalUnmarkedCentralFiberLocalOrbit
open CannasHarness.Chapter28ActualPrimitiveOrbitSupportBridge

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- Connectedness of the attained original vector fiber is the only
remaining input needed to globalize this actual local orbit equality.
Compactness of M and convexity of its image are not needed here. -/
theorem actualOriginalUnmarked_centerFiber_eq_orbit_of_preconnected
    {K : Type} [Fintype K] (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (a : K → N → ℤ)
    (P : ActualOriginalUnmarkedCentralFiberPatch ψ p μ a)
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set (D →L[ℝ] ℝ)))) :
    μ ⁻¹' ({μ p} : Set (D →L[ℝ] ℝ)) = ψ.orbit p :=
  actualNativeStockMoment_centerFiber_eq_orbit_of_local ψ Ω μ hμ p hConn
    P.window P.window_open P.center_mem (fun q hq h ↦ (P.local_fiber_orbit q hq).mp h)

variable [PreconnectedSpace M] [CompactSpace M]

/-- This conditional original global support uses the independently
explicit actual convex range and connected attained vector fiber. The
primitive directions retain the literal lattice of the same full
stabilizer. No book marking or unproved global geometry is inferred. -/
theorem exists_actualOriginalUnmarkedPrimitive_supports_of_convexPreconnected
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N)
    (hCv : Convex ℝ (range μ))
    (hConn : IsPreconnected (μ ⁻¹' ({μ p} : Set (D →L[ℝ] ℝ)))) :
    ∃ (K : Type) (hK : Fintype K) (φ : K → ψ.stabilizer p →ₜ* Circle),
      letI : Fintype K := hK
      ∃ L : ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ,
        let a := actualUnmarkedPrimitiveCharacterColumn L
        μ ⁻¹' ({μ p} : Set (D →L[ℝ] ℝ)) = ψ.orbit p ∧
        ∀ (k : K) (q : M), μ q (actualUnmarkedPrimitiveAmbientVelocity a k) ≤
          μ p (actualUnmarkedPrimitiveAmbientVelocity a k) := by
  obtain ⟨K,hK,φ,L,_χ,_hφ,_hInv,_hPrim,_hRng,⟨P⟩⟩ :=
    exists_actualOriginalUnmarkedCentralFiber_localOrbit ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  let a := actualUnmarkedPrimitiveCharacterColumn L
  have hF := actualOriginalUnmarked_centerFiber_eq_orbit_of_preconnected ψ p Ω μ hμ a P hConn
  refine ⟨K,hK,φ,L,hF,?_⟩
  intro k
  exact actualNativeStockMoment_globalSupport_of_centerFiberOrbit ψ Ω μ hμ p
    (actualUnmarkedPrimitiveAmbientVelocity a k) hCv hF (P.primitive_local_max k)

#print axioms actualOriginalUnmarked_centerFiber_eq_orbit_of_preconnected
#print axioms exists_actualOriginalUnmarkedPrimitive_supports_of_convexPreconnected
end CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports

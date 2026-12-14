import CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalNativeConnectedFullH
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- The established equality with the identity component of the
actual original stabilizer gives connectedness as the literal
embedded subset of the same original torus. No book data,
compactness of M, or global moment-fiber premise is used. -/
theorem actualOriginalFullStabilizer_isConnected_noMark
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    IsConnected (ψ.stabilizer p : Set G) := by
  obtain ⟨_S,_P,_hB,_K,_b,_φ,_hF,_hEig,_hC,_hBij,hOne⟩ :=
    exists_actualUnmarkedToricStabilizer_characters_bijective ψ p Ω μ hμ hω hEff hToric
  let H := ψ.stabilizer p
  have hU : IsConnected (univ : Set H) :=
    hOne ▸ isConnected_connectedComponent
  have hI : (Subtype.val : H → G) '' (univ : Set H) = (H : Set G) := by
    ext z
    constructor
    · rintro ⟨g,_,rfl⟩
      exact g.property
    · intro hz
      exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩
  rw [← hI]
  exact hU.image _ continuous_subtype_val.continuousOn

#print axioms actualOriginalFullStabilizer_isConnected_noMark
end CannasHarness.Chapter28ActualOriginalNativeConnectedFullH

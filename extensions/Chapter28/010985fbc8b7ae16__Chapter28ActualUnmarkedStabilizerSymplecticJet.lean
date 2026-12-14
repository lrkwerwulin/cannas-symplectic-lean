import CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
import CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualFullStabilizerMarkFromRange
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- The entire original form at the actual fixed point is preserved
by the native full-stabilizer representation, in the original slots. -/
theorem actualUnmarkedStabilizerDerivative_preserves_form
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (hω : ψ.IsSymplectic Ω) (h : ψ.stabilizer p) (u v : E) :
    actualNativeOrbitBilinear Ω.form p
        (actualUnmarkedFullStabilizerDerivative ψ p h u)
        (actualUnmarkedFullStabilizerDerivative ψ p h v) =
      actualNativeOrbitBilinear Ω.form p u v := by
  simp only [actualUnmarkedFullStabilizerDerivative_apply]
  have h₀ := actualNativeOrbitBilinear_pullback Ω.form (ψ.action h.val) (hω h.val) p u v
  dsimp only at h₀
  rwa [show ψ.action h.val p = p from h.property] at h₀

/-- The real tangent range of the actual original orbit is fixed
pointwise by the full derivative representation, not only by H₀. -/
theorem actualUnmarkedStabilizerDerivative_fixes_orbit_range
    (ψ : SmoothAction D G E M) (p : M) (h : ψ.stabilizer p) (w : E)
    (hw : w ∈ (mfderiv Iɢ Iₘ (fun g : G ↦ ψ.action g p) 1 :
      D →L[ℝ] E).toLinearMap.range) :
    actualUnmarkedFullStabilizerDerivative ψ p h w = w := by
  obtain ⟨v,rfl⟩ := hw
  rw [actualUnmarkedFullStabilizerDerivative_apply]
  exact actualOriginalStockStabilizer_fixesNativeOrbitJet ψ p h v

/-- Compactness is for the literal stabilizer subtype in the original
ambient compact torus, including any finite component group. -/
theorem actualUnmarkedStabilizer_compactSpace [T2Space M]
    (ψ : SmoothAction D G E M) (p : M) : CompactSpace (ψ.stabilizer p) :=
  isCompact_iff_compactSpace.mp (actualSmoothStockStabilizer_isClosed ψ p).isCompact

#print axioms actualUnmarkedStabilizerDerivative_preserves_form
#print axioms actualUnmarkedStabilizerDerivative_fixes_orbit_range
#print axioms actualUnmarkedStabilizer_compactSpace
end CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet

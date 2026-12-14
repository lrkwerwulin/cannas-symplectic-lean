import CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold
namespace RawActualUnmarkedStabilizerDerivative
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

theorem actual_raw_full_native_derivative_representation
    (ψ : SmoothAction D G E M) (p : M) :
    ∃ J : ψ.stabilizer p →* (E ≃L[ℝ] E),
      (∀ (h : ψ.stabilizer p) (v : E), J h v = mfderiv Iₘ Iₘ (ψ.action h.val) p v) ∧
      Continuous (fun h : ψ.stabilizer p ↦ (J h).toContinuousLinearMap) :=
  ⟨actualUnmarkedFullStabilizerDerivative ψ p,
    actualUnmarkedFullStabilizerDerivative_apply ψ p,
    actualUnmarkedFullStabilizerDerivative_operator_continuous ψ p⟩

omit [T2Space M] in
theorem actual_raw_full_native_symplectic_and_orbit_fix [FiniteDimensional ℝ E]
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (hψ : ψ.IsSymplectic Ω)
    (h : ψ.stabilizer p) :
    (∀ u v : E, actualNativeOrbitBilinear Ω.form p
      (actualUnmarkedFullStabilizerDerivative ψ p h u)
      (actualUnmarkedFullStabilizerDerivative ψ p h v) = actualNativeOrbitBilinear Ω.form p u v) ∧
    (∀ z : D, actualUnmarkedFullStabilizerDerivative ψ p h
      (mfderiv 𝓘(ℝ,D) Iₘ (fun g : G ↦ ψ.action g p) 1 z) =
      mfderiv 𝓘(ℝ,D) Iₘ (fun g : G ↦ ψ.action g p) 1 z) :=
  ⟨actualUnmarkedStabilizerDerivative_preserves_form ψ p Ω hψ h,
    fun z ↦ actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h _ ⟨z,rfl⟩⟩

#print axioms actual_raw_full_native_derivative_representation
#print axioms actual_raw_full_native_symplectic_and_orbit_fix
end RawActualUnmarkedStabilizerDerivative

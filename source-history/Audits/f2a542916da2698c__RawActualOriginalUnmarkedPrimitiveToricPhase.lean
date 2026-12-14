import CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
noncomputable section
open Set Function Module Topology
open scoped ContDiff Manifold
namespace RawActualOriginalUnmarkedPrimitiveToricPhase
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualOriginalUnmarkedPrimitiveToricPhase
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_original_primitive_inverse_has_exact_actual_stabilizer
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (K : Type) (hK : Fintype K),
      letI : Fintype K := hK
      ∃ (a : K → N → ℤ) (χ : (ψ.stabilizer p) ≃ₜ* (K → Circle)),
        (∀ t : K → Circle, (χ.symm t).val = actualIntegerArrayMonomial a t) ∧
        (∀ (j : K) (m : ℤ) (z : N → ℤ), 0 < m → m • z = a j → m = 1) ∧
        IsClosedEmbedding (actualIntegerArrayMonomial a) ∧
        range (actualIntegerArrayMonomial a) = (ψ.stabilizer p : Set G) := by
  obtain ⟨-,-,-,K,hK,-,_φ,L,χ,-,hInv,hPrim,hEmb,hRng,-⟩ :=
    exists_actualOriginalUnmarkedPrimitiveToricPhase ψ p Ω μ hμ hω hEff hToric
  letI : Fintype K := hK
  refine ⟨K,hK,actualUnmarkedPrimitiveCharacterColumn L,χ,hInv,?_,hEmb,hRng⟩
  intro j m z hm hz
  rcases Int.isUnit_iff.mp (hPrim j m z hz) with h | h
  · exact h
  · omega

theorem raw_actual_primitive_phase_has_original_native_rotation
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (hK : Fintype K),
        letI : Fintype K := hK
        ∃ (a : K → N → ℤ) (b : Basis K ℂ S.W),
          (∀ t : K → Circle, ψ.action (actualIntegerArrayMonomial a t) p = p) ∧
          ∀ (t : K → Circle) (j : K),
            mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action (actualIntegerArrayMonomial a t)) p (b j).val =
              ((t j : ℂ) • b j).val := by
  obtain ⟨S,P,-,K,hK,b,_φ,L,χ,-,hInv,-,-,-,hJet⟩ :=
    exists_actualOriginalUnmarkedPrimitiveToricPhase ψ p Ω μ hμ hω hEff hToric
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  letI : Fintype K := hK
  refine ⟨S,P,K,hK,actualUnmarkedPrimitiveCharacterColumn L,b,?_,hJet⟩
  intro t
  rw [←hInv t]
  exact (χ.symm t).property

#print axioms raw_original_primitive_inverse_has_exact_actual_stabilizer
#print axioms raw_actual_primitive_phase_has_original_native_rotation
end RawActualOriginalUnmarkedPrimitiveToricPhase

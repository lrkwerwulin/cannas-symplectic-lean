import CannasHarness.Chapter28ActualUnmarkedHaarCharacterFinitePhase
import CannasHarness.Chapter28ActualFiniteKernelWeightSurjective

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualClosedFullStabilizerFinitePhase
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalWholeHaarCharacters
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28ActualUnmarkedHaarSliceRank
open CannasHarness.Chapter28ActualUnmarkedHaarCharacterFinitePhase
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
open CannasHarness.Chapter28ActualFiniteKernelWeightSurjective

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- The actual subgroup equals its identity component because the
same faithful original characters are already onto from its finite
identity-component phase. We require the toric half dimension, not
a given isomorphism to a marked torus. -/
theorem actualUnmarkedHaarCharacterTuple_surjective_and_component_eq
    {K : Type} [Fintype K] (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
    ∀ (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
    (∀ (j : K) (h : ψ.stabilizer p),
      mfderiv Iₘ Iₘ (ψ.action h.val) p (b j).val = ((φ j h : ℂ) • b j).val) →
    Injective (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) →
    Surjective (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) ∧
    connectedComponent (1 : ψ.stabilizer p) = univ := by
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  intro b φ hEig hInj
  obtain ⟨k,a,f,hk,-,he,-,hRange,hFin⟩ := exists_actualOriginalStabilizer_finite_phase ψ p
  obtain ⟨A,-,-,hA⟩ := actualUnmarkedHaarSlice_phase_integer_rows ψ p Ω S P a f he b φ hEig
  let F (h : ψ.stabilizer p) (j : K) := φ j h
  have hF1 : F 1 = 1 := funext (fun j ↦ map_one (φ j))
  have hEq (t : Fin k → Circle) : F (f t) = actualWeightPhaseHom A t := funext (fun j ↦ hA j t)
  have hAfinite : ((actualWeightPhaseHom A) ⁻¹' {1}).Finite := by
    refine (hFin 1).subset ?_
    intro t ht
    have ht' : actualWeightPhaseHom A t = 1 := ht
    exact hInj ((hEq t).trans (ht'.trans hF1.symm))
  have hCard := actualUnmarkedHaarSlice_basis_card ψ p Ω S P hToric b
  have hRank : Fintype.card (Fin k) = Fintype.card K :=
    Fintype.card_fin k |>.trans (hk.trans hCard.symm)
  have hPhaseSurj := actualWeightPhaseHom_surjective_of_finite_kernel A hRank hAfinite
  have hf : Surjective f := by
    intro h
    obtain ⟨t,ht⟩ := hPhaseSurj (F h)
    exact ⟨t,hInj ((hEq t).trans ht)⟩
  refine ⟨?_,hRange.symm.trans (range_eq_univ.mpr hf)⟩
  intro t
  obtain ⟨c,hc⟩ := hPhaseSurj t
  exact ⟨f c,(hEq c).trans hc⟩

variable [PreconnectedSpace M]

/-- The raw effective toric original data constructs its own same
native W, compatible Hermitian data and finite shared character
basis. The true continuous tuple is bijective and the actual whole
stabilizer is connected. Primitive ambient marks are not asserted. -/
theorem exists_actualUnmarkedToricStabilizer_characters_bijective
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1)
    (hToric : finrank ℝ E = 2 * Fintype.card N) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      P.B = (actualNativeOrbitBilinear Ω.form p).restrict S.W ∧
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (K : Type) (b : Basis K ℂ S.W) (φ : K → (ψ.stabilizer p) →ₜ* Circle),
        Finite K ∧
        (∀ (j : K) (h : ψ.stabilizer p),
          mfderiv Iₘ Iₘ (ψ.action h.val) p (b j).val = ((φ j h : ℂ) • b j).val) ∧
        Continuous (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) ∧
        Bijective (fun (h : ψ.stabilizer p) (j : K) ↦ φ j h) ∧
        connectedComponent (1 : ψ.stabilizer p) = univ := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  obtain ⟨P,hPB,K,b,φ,hFin,-,hEig,hInj⟩ :=
    exists_actualOriginalWholeHaarFaithfulCharacterFrame ψ p Ω S hω hEff
  letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
  letI : Finite K := hFin
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨hSurj,hConnected⟩ :=
    actualUnmarkedHaarCharacterTuple_surjective_and_component_eq ψ p Ω S P hToric b φ hEig hInj
  exact ⟨S,P,hPB,K,b,φ,hFin,hEig,continuous_pi (fun j ↦ (φ j).continuous),⟨hInj,hSurj⟩,hConnected⟩

#print axioms actualUnmarkedHaarCharacterTuple_surjective_and_component_eq
#print axioms exists_actualUnmarkedToricStabilizer_characters_bijective
end CannasHarness.Chapter28ActualUnmarkedToricStabilizerConnected

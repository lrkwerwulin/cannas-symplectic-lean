import CannasHarness.Chapter28ActualOriginalWholeHaarCharacters

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalWholeHaarCharacters
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalWholeHaarCharacters
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_whole_H_compatible_Hermitian_signed_original_pairing
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (P : NativeCompatibleHermitianData S.W),
      (∀ x y : S.W, (nativeHermitianPairing P x y).im = Form.eval₂ Ω.form p x.val y.val) ∧
      (∀ x : S.W, x ≠ 0 → 0 < Form.eval₂ Ω.form p x.val (P.J x).val) := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  obtain ⟨P,hP,-,-,-,hi⟩ := exists_actualOriginalWholeHaarCompatibleHermitian ψ p Ω S hω
  refine ⟨S,P,hi,fun x hx ↦ ?_⟩
  have he := P.compatible_positive x hx
  rw [hP] at he
  exact (actualNativeOrbitBilinear_eval Ω.form p x.val (P.J x).val) ▸ he

theorem raw_effective_moment_action_yields_whole_stabilizer_complex_basis
    [PreconnectedSpace M]
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1) :
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
        (P : NativeCompatibleHermitianData S.W),
      letI : Module ℂ S.W := nativeJComplexModule P.J P.square_neg
      ∃ (ι : Type) (b : Basis ι ℂ S.W) (φ : ι → (ψ.stabilizer p) →ₜ* Circle),
        Finite ι ∧
        (∀ (i : ι) (h : ψ.stabilizer p), mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p (b i).val =
          ((φ i h : ℂ) • b i).val) ∧ Injective (fun (h : ψ.stabilizer p) (i : ι) ↦ φ i h) := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  obtain ⟨P,-,ι,b,φ,hFin,-,he,hi⟩ :=
    exists_actualOriginalWholeHaarFaithfulCharacterFrame ψ p Ω S hω hEff
  exact ⟨S,P,ι,b,φ,hFin,he,hi⟩

#print axioms raw_whole_H_compatible_Hermitian_signed_original_pairing
#print axioms raw_effective_moment_action_yields_whole_stabilizer_complex_basis
end RawActualOriginalWholeHaarCharacters

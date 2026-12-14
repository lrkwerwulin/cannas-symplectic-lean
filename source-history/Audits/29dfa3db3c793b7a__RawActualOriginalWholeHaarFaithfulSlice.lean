import CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Function
open scoped ContDiff Manifold
namespace RawActualOriginalWholeHaarFaithfulSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalWholeHaarFaithfulSlice

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_same_original_slice_identity_jet_without_effectivity
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω)
    (h : ψ.stabilizer p) (hh : ∀ w : S.W,
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p w.val = w.val) :
    ∀ x : E, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p x = x := by
  have he : actualOriginalFullHaarSliceRep ψ p Ω S h = 1 := by
    apply ContinuousLinearEquiv.ext
    funext w
    apply Subtype.ext
    exact hh w
  exact fun x ↦ congrArg (fun L : E →L[ℝ] E ↦ L x)
    ((actualOriginalWholeHaarSliceRep_eq_one_iff_identity_jet ψ p Ω S hω h).mp he)

theorem raw_effective_hamiltonian_action_produces_faithful_native_slice
    [PreconnectedSpace M]
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω)
    (hEff : ∀ g : G, (∀ q : M, ψ.action g q = q) → g = 1) :
    ∃ S : ActualOriginalFullHaarSymplecticSlice ψ p Ω,
      ∀ h k : ψ.stabilizer p,
        (∀ w : S.W, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p w.val =
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action k.val) p w.val) → h = k := by
  obtain ⟨S,-,hQ,-⟩ := exists_actualOriginalWholeHaarFaithfulSlice ψ p Ω μ hμ hω hEff
  refine ⟨S,fun h k he ↦ hQ ?_⟩
  apply ContinuousLinearEquiv.ext
  funext w
  apply Subtype.ext
  exact he w

#print axioms raw_same_original_slice_identity_jet_without_effectivity
#print axioms raw_effective_hamiltonian_action_produces_faithful_native_slice
end RawActualOriginalWholeHaarFaithfulSlice

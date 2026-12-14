import CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped ContDiff Manifold
namespace RawActualOriginalFullHaarSymplecticSlice
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem actual_raw_entire_original_H_projection (ψ : SmoothAction D G E M) (p : M) :
    let U := (mfderiv 𝓘(ℝ,D) Iₘ (fun g : G ↦ ψ.action g p) 1 : D →L[ℝ] E).toLinearMap.range
    ∃ P : E →L[ℝ] U,
      let A := actualOriginalFullHaarOrbitProjection ψ p P
      (∀ u : U, A u.val = u) ∧ IsCompl U A.ker ∧
        ∀ (h : ψ.stabilizer p) (x : E),
          A (mfderiv Iₘ Iₘ (ψ.action h.val) p x) = A x := by
  obtain ⟨P,-,hRetr,hEquiv,hV,-⟩ := exists_actualOriginalFullHaarOrbitComplement ψ p
  exact ⟨P,hRetr,hV,hEquiv⟩

theorem actual_raw_original_W_from_true_Haar_no_mark
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω) :
    let U := (mfderiv 𝓘(ℝ,D) Iₘ (fun g : G ↦ ψ.action g p) 1 : D →L[ℝ] E).toLinearMap.range
    let β := actualNativeOrbitBilinear Ω.form p
    ∃ (P : E →L[ℝ] U) (W : Submodule ℝ E) (ρ : ψ.stabilizer p →* (W ≃L[ℝ] W)),
      W = (actualOriginalFullHaarOrbitProjection ψ p P).ker ⊓
        Submodule.orthogonalBilin β U ∧
      U ⊔ W = Submodule.orthogonalBilin β U ∧ Disjoint U W ∧
      (β.restrict W).Nondegenerate ∧
      Continuous (fun h : ψ.stabilizer p ↦ (ρ h).toContinuousLinearMap) ∧
      (∀ (h : ψ.stabilizer p) (w : W),(ρ h w).val = mfderiv Iₘ Iₘ (ψ.action h.val) p w.val) ∧
      ∀ (h : ψ.stabilizer p) (u v : W),(β.restrict W) (ρ h u) (ρ h v) = (β.restrict W) u v := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  refine ⟨S.priorProjection,S.W,actualOriginalFullHaarSliceRep ψ p Ω S,?_,
    S.orbit_slice_split,S.orbit_slice_disjoint,S.slice_form_nondegenerate,
    actualOriginalFullHaarSliceRep_continuous ψ p Ω S,
    actualOriginalFullHaarSliceRep_apply ψ p Ω S,
    actualOriginalFullHaarSliceRep_preserves ψ p Ω S hω⟩
  have h := S.actual_slice
  rw [S.actual_haar_kernel] at h
  exact h

#print axioms actual_raw_entire_original_H_projection
#print axioms actual_raw_original_W_from_true_Haar_no_mark
end RawActualOriginalFullHaarSymplecticSlice

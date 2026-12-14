import CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualOriginalWholeHaarLagrangianDual
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Chapter28ActualOriginalFullStabilizerHaarSymplecticSlice
open CannasHarness.Chapter28ActualOriginalFullHaarOrbitRightInverse
open CannasHarness.Chapter28ActualOrbitIsotropicDualSection
open CannasHarness.Chapter28ActualOriginalWholeHaarLagrangianDual

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local instance originalAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance originalLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

theorem raw_whole_original_H_corrected_actual_dual
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω) (hω : ψ.IsSymplectic Ω) :
    let U := actualOriginalFullHaarOrbitRange ψ p
    let Z := actualOriginalFullHaarSliceOrthogonal ψ p Ω S
    let B := actualNativeOrbitBilinear Ω.form p
    ∃ C : (U →L[ℝ] ℝ) →ₗ[ℝ] Z,
      (∀ (f : U →L[ℝ] ℝ) (u : U), B (C f).val u.val = f u) ∧
      IsCompl (U.comap Z.subtype) C.range ∧
      Submodule.orthogonalBilin (B.restrict Z) C.range = C.range ∧
      ∀ (h : ψ.stabilizer p) (z : Z),
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p z.val = z.val := by
  obtain ⟨s,-,-,hC,-,-,hComp,-,hLag,-,-,hZF,-⟩ := exists_actualOriginalWholeHaarLagrangianDual ψ p Ω S hω
  let C := actualOrbitIsotropicCorrection (actualNativeOrbitBilinear Ω.form p)
    (actualOriginalFullHaarOrbitRange ψ p) (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalOrbitRange_le_fullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s)
  exact ⟨C,fun f u ↦ congrArg (fun L : (actualOriginalFullHaarOrbitRange ψ p) →L[ℝ] ℝ ↦ L u) (hC f),
    hComp,hLag,hZF⟩

theorem raw_original_moment_action_produces_signed_dual_block
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M)
    (μ : M → D →L[ℝ] ℝ) (hμ : IsMomentMap ψ Ω μ) (hω : ψ.IsSymplectic Ω) :
    let U := actualOriginalFullHaarOrbitRange ψ p
    let B := actualNativeOrbitBilinear Ω.form p
    ∃ (S : ActualOriginalFullHaarSymplecticSlice ψ p Ω)
      (C : (U →L[ℝ] ℝ) →ₗ[ℝ] actualOriginalFullHaarSliceOrthogonal ψ p Ω S),
      (∀ f : U →L[ℝ] ℝ,(actualOriginalFullHaarOrbitDualReadout ψ p Ω S) (C f) = f) ∧
      ∀ (u v : U) (f g : U →L[ℝ] ℝ) (w z : S.W),
        B (u.val+(C f).val+w.val) (v.val+(C g).val+z.val) =
          f v-g u+(B.restrict S.W) w z := by
  obtain ⟨S⟩ := exists_actualOriginalFullHaarSymplecticSlice ψ p Ω μ hμ hω
  obtain ⟨s,-,-,hC,-,-,-,-,-,-,-,-,hTensor⟩ :=
    exists_actualOriginalWholeHaarLagrangianDual ψ p Ω S hω
  let C := actualOrbitIsotropicCorrection (actualNativeOrbitBilinear Ω.form p)
    (actualOriginalFullHaarOrbitRange ψ p) (actualOriginalFullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalOrbitRange_le_fullHaarSliceOrthogonal ψ p Ω S)
    (actualOriginalFullHaarOrbitDualSection ψ p Ω S hω s)
  exact ⟨S,C,hC,hTensor⟩

#print axioms raw_whole_original_H_corrected_actual_dual
#print axioms raw_original_moment_action_produces_signed_dual_block
end RawActualOriginalWholeHaarLagrangianDual

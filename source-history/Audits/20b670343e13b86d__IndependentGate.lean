import CannasHarness.Chapter30ActualOriginalGlobalMixedSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Bundle Topology
open scoped ContDiff Manifold
namespace ActualOriginalInitialMixedRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

/-- Literal original embeddings and pullback equality on the
noncompact common base ℝ, and two different ambient models.
There is no supplied global or local comparison in this audit. -/
theorem actual_mixed_extension_over_noncompact_marking
    (j₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (j₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (ω₀ : SymplecticForm E₀ E₀) (ω₁ : SymplecticForm E₁ E₁)
    (hj₀ : IsSmoothEmbedding (E:=E₀) (F:=ℝ) (j₀ : ℝ→E₀))
    (hj₁ : IsSmoothEmbedding (E:=E₁) (F:=ℝ) (j₁ : ℝ→E₁))
    (hCommon : Form.pullback (E:=ℝ) (F:=E₀) j₀ ω₀.form = Form.pullback (E:=ℝ) (F:=E₁) j₁ ω₁.form) :
    ∃ L : ℝ→E₀→L[ℝ]E₁,
      ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ L) ∧
      (∀ z w : ℝ, L z ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) w) = (mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) w) ∧
      ∀ (z : ℝ) (v : E₀) (w : ℝ),
        Form.eval₂ ω₁.form (j₁ z) (L z v) ((mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) w) =
          Form.eval₂ ω₀.form (j₀ z) v ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) w) :=
  exists_actual_original_smooth_mixedComparison j₀ j₁ ω₀ ω₁ hj₀ hj₁ hCommon

#print axioms actual_mixed_extension_over_noncompact_marking
end ActualOriginalInitialMixedRaw

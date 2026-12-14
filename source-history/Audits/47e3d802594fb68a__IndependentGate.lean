import CannasHarness.Chapter30ActualMarkedHaarCrossAverage
import CannasHarness.Chapter30ActualMarkedHaarAverageSmooth

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open Set Function MeasureTheory Bundle
open scoped ContDiff Manifold
namespace ActualNativeMarkedCrossRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

variable {D G : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]

/-- Raw actual moving-base derivative in recognizable stock tangent
models. There is no fixed-base or commutativity assumption. -/
theorem literal_moving_mark_chain
    (a : SmoothAction D G ℝ ℝ) (b : SmoothAction D G E₀ E₀)
    (j : C^∞⟮IZ,ℝ;I0,E₀⟯)
    (hj : ∀ g z, j (a.action g z) = b.action g (j z))
    (g : G) (z u : ℝ) :
    (mfderiv I0 I0 (b.action g) (j z) : E₀→L[ℝ]E₀) ((mfderiv IZ I0 j z : ℝ→L[ℝ]E₀) u) =
      (mfderiv IZ I0 j (a.action g z) : ℝ→L[ℝ]E₀) ((mfderiv IZ IZ (a.action g) z : ℝ→L[ℝ]ℝ) u) :=
  actual_markedEmbeddingJet_natural a b j hj g z u

variable [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- This literal audit independently joins the prior exact smooth
total map to the two new equations, on the same non-auxiliary
Bochner integral and actual original tensors. -/
theorem literal_actual_marked_haar_mixed
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G E₀ E₀) (b₁ : SmoothAction D G E₁ E₁)
    (j₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (j₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (L : ℝ→E₀→L[ℝ]E₁)
    (he₀ : ∀ g z, j₀ (a.action g z) = b₀.action g (j₀ z))
    (he₁ : ∀ g z, j₁ (a.action g z) = b₁.action g (j₁ z))
    (hL : ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ L))
    (ω₀ : SymplecticForm E₀ E₀) (ω₁ : SymplecticForm E₁ E₁)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (hj : ∀ z u, L z ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) u) = (mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) u)
    (hx : ∀ (z : ℝ) (v : E₀) (u : ℝ),
      Form.eval₂ ω₁.form (j₁ z) (L z v) ((mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) u) =
        Form.eval₂ ω₀.form (j₀ z) v ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) u)) :
    ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞
      (actualMarkedHaarAverageTotal a b₀ b₁ j₀ j₁ L (actualMarkedUnitHaar G)) ∧
    (∀ t : TangentBundle IZ ℝ, actualMarkedHaarAverageTotal a b₀ b₁ j₀ j₁ L (actualMarkedUnitHaar G)
      (actualMarkedTangentDerivative j₀ t) = actualMarkedTangentDerivative j₁ t) ∧
    ∀ (z : ℝ) (v : E₀) (u : ℝ),
      Form.eval₂ ω₁.form (j₁ z)
        (show E₁ from ∫ g : G, actualMarkedHaarIntegrandValue a b₀ b₁ j₀ j₁ L z v g ∂(actualMarkedUnitHaar G))
        ((mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) u) =
      Form.eval₂ ω₀.form (j₀ z) v ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) u) := by
  letI : IsProbabilityMeasure (actualMarkedUnitHaar G) := ⟨actual_markedUnitHaar_univ⟩
  exact ⟨actual_markedHaarAverageTotal_contMDiff a b₀ b₁ j₀ j₁ L he₀ he₁ hL
      (actualMarkedUnitHaar G) actual_markedUnitHaar_univ,
    actual_markedUnitHaarAverageTotal_marking a b₀ b₁ j₀ j₁ L he₀ he₁ hj,
    actual_markedUnitHaarAverageValue_mixed a b₀ b₁ j₀ j₁ L he₀ he₁ hL ω₀ ω₁ hω₀ hω₁ hx⟩

#print axioms literal_moving_mark_chain
#print axioms literal_actual_marked_haar_mixed
end ActualNativeMarkedCrossRaw

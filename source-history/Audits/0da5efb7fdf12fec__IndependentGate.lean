import CannasHarness.Chapter30ActualEquivariantSmoothSymplecticJet
import CannasHarness.Chapter30ActualMarkedHaarAverageSmooth

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Bundle Topology MeasureTheory
open scoped ContDiff Manifold
namespace ActualNativeMarkedSmoothDefectRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

variable {D G : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [T2Space G] [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- The actual corrected family of the very same normalized Haar
average, with raw native marking, Ω evaluations and moving derivatives.
The initial smooth mixed family is given, not constructed. -/
theorem actual_corrected_same_Haar_family
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G E₀ E₀) (b₁ : SmoothAction D G E₁ E₁)
    (j₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (j₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (he₀ : ∀ g z, j₀ (a.action g z) = b₀.action g (j₀ z))
    (he₁ : ∀ g z, j₁ (a.action g z) = b₁.action g (j₁ z))
    (ω₀ : SymplecticForm E₀ E₀) (ω₁ : SymplecticForm E₁ E₁)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (L : ℝ→E₀→L[ℝ]E₁)
    (hL : ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ L))
    (hCross : ActualMarkedCrossExtension j₀ j₁ ω₀ ω₁ L)
    (hCoi : ∀ (z : ℝ) (v : E₀),
      (∀ w : ℝ, Form.eval₂ ω₀.form (j₀ z) v ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) w) = 0) →
      ∃ w : ℝ, (mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) w = v)
    (hDim : Module.finrank ℝ E₀ = Module.finrank ℝ E₁) :
    letI : IsProbabilityMeasure (actualMarkedUnitHaar G) := ⟨actual_markedUnitHaar_univ⟩
    let A := actualMarkedHaarAveragedLinear a b₀ b₁ j₀ j₁ L he₀ he₁ hL (actualMarkedUnitHaar G)
    let hA := actual_markedUnitHaarAveragedLinear_crossExtension a b₀ b₁ j₀ j₁ L he₀ he₁ hL ω₀ ω₁ hω₀ hω₁ hCross
    let C := actualMarkedCorrectedLinear j₀ j₁ ω₀ ω₁ A hA
    ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ C) ∧
    (∀ (g : G) (z : ℝ) (v : E₀), C (a.action g z) ((mfderiv I0 I0 (b₀.action g) (j₀ z) : E₀→L[ℝ]E₀) v) =
      (mfderiv I1 I1 (b₁.action g) (j₁ z) : E₁→L[ℝ]E₁) (C z v)) ∧
    ∀ z : ℝ, Bijective (C z) ∧
      (∀ w : ℝ, C z ((mfderiv IZ I0 j₀ z : ℝ→L[ℝ]E₀) w) = (mfderiv IZ I1 j₁ z : ℝ→L[ℝ]E₁) w) ∧
      ∀ v w : E₀, Form.eval₂ ω₁.form (j₁ z) (C z v) (C z w) = Form.eval₂ ω₀.form (j₀ z) v w := by
  letI : IsProbabilityMeasure (actualMarkedUnitHaar G) := ⟨actual_markedUnitHaar_univ⟩
  let A := actualMarkedHaarAveragedLinear a b₀ b₁ j₀ j₁ L he₀ he₁ hL (actualMarkedUnitHaar G)
  have hA : ActualMarkedCrossExtension j₀ j₁ ω₀ ω₁ A :=
    actual_markedUnitHaarAveragedLinear_crossExtension a b₀ b₁ j₀ j₁ L he₀ he₁ hL ω₀ ω₁ hω₀ hω₁ hCross
  have hS : ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ A) :=
    actual_markedHaarAverageTotal_contMDiff a b₀ b₁ j₀ j₁ L he₀ he₁ hL
      (actualMarkedUnitHaar G) actual_markedUnitHaar_univ
  have hEq : ActualMarkedLinearCovariance a b₀ b₁ j₀ j₁ A :=
    actual_markedUnitHaarAverage_covariance a b₀ b₁ j₀ j₁ L he₀ he₁ hL
  exact actual_markedCorrectedLinear_smooth_equivariant_symplectic a b₀ b₁ j₀ j₁ he₀ he₁
    ω₀ ω₁ hω₀ hω₁ A hA hEq hS hCoi hDim

#print axioms actual_corrected_same_Haar_family
end ActualNativeMarkedSmoothDefectRaw

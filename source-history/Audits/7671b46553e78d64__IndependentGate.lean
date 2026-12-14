import CannasHarness.Chapter30ActualMarkedHaarAverageSmooth
import CannasHarness.Chapter30ActualMarkedHaarAverageCovariance

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

noncomputable section
open Set Function MeasureTheory Filter
open scoped ContDiff Manifold
namespace ActualNativeMarkedAverageRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

/-- Independent same-average test: true native total-space smoothness
and the original moving-fibre derivative covariance share exactly
one Haar integral and one input family. -/
theorem actual_two_marked_manifolds_canonical_average {D G : Type}
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
    [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G E₀ E₀) (b₁ : SmoothAction D G E₁ E₁)
    (j₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (j₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (L : ℝ→E₀→L[ℝ]E₁)
    (hj₀ : ∀ g z, j₀ (a.action g z) = b₀.action g (j₀ z))
    (hj₁ : ∀ g z, j₁ (a.action g z) = b₁.action g (j₁ z))
    (hL : ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap j₀ j₁ L)) :
    ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞
      (actualMarkedHaarAverageTotal a b₀ b₁ j₀ j₁ L (actualMarkedUnitHaar G)) ∧
    ∀ (k : G) (z : ℝ) (v : E₀),
      actualMarkedHaarAverageValue a b₀ b₁ j₀ j₁ L (actualMarkedUnitHaar G) (a.action k z)
        ((mfderiv I0 I0 (b₀.action k) (j₀ z) : E₀→L[ℝ]E₀) v) =
      (mfderiv I1 I1 (b₁.action k) (j₁ z) : E₁→L[ℝ]E₁)
        (show E₁ from actualMarkedHaarAverageValue a b₀ b₁ j₀ j₁ L (actualMarkedUnitHaar G) z v) := by
  letI : IsProbabilityMeasure (actualMarkedUnitHaar G) := ⟨actual_markedUnitHaar_univ⟩
  exact ⟨actual_markedHaarAverageTotal_contMDiff a b₀ b₁ j₀ j₁ L hj₀ hj₁ hL
    (actualMarkedUnitHaar G) actual_markedUnitHaar_univ,
    actual_markedUnitHaarAverage_covariance a b₀ b₁ j₀ j₁ L hj₀ hj₁ hL⟩

def rawTrivialRealAction {D G : Type} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace G] [ChartedSpace D G] : SmoothAction D G ℝ ℝ where
  action _ x := x
  one _ := rfl
  mul _ _ _ := rfl
  smooth := contMDiff_snd

def rawRealIdentityMark : C^∞⟮IZ,ℝ;IZ,ℝ⟯ :=
  ⟨id,contMDiff_id⟩

def rawVaryingRealComparison (z : ℝ) : ℝ→L[ℝ]ℝ :=
  (z+1) • ContinuousLinearMap.id ℝ ℝ

/-- A genuine nonzero varying comparison in the trivial action,
showing the actual Haar mass is one, not an arbitrary factor. -/
theorem actual_Haar_average_normalized_varying_slope {D G : Type}
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (z v : ℝ) :
    actualMarkedHaarAverageValue (rawTrivialRealAction (D:=D) (G:=G)) rawTrivialRealAction rawTrivialRealAction
      rawRealIdentityMark rawRealIdentityMark rawVaryingRealComparison (actualMarkedUnitHaar G) z v = (z+1)*v := by
  let a := rawTrivialRealAction (D:=D) (G:=G)
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  have hI (g : G) :
      actualMarkedHaarIntegrandValue a a a rawRealIdentityMark rawRealIdentityMark rawVaryingRealComparison z v g = (z+1)*v := by
    change (mfderiv IZ IZ id z : ℝ→L[ℝ]ℝ)
      (rawVaryingRealComparison z ((mfderiv IZ IZ id z : ℝ→L[ℝ]ℝ) v)) = (z+1)*v
    rw [mfderiv_id]
    rfl
  calc
    _ = ∫ _ : G, (z+1)*v ∂ν := integral_congr_ae (Eventually.of_forall hI)
    _ = _ := by
      rw [integral_const]
      have hOne : ν.real (univ : Set G) = 1 := by simp [measureReal_def]
      rw [hOne,one_smul]

#print axioms actual_two_marked_manifolds_canonical_average
#print axioms actual_Haar_average_normalized_varying_slope
end ActualNativeMarkedAverageRaw

import CannasHarness.Chapter30ActualOriginalGlobalMixedSection
import CannasHarness.Chapter30ActualMarkedHaarAverageSmooth
import CannasHarness.Chapter30ActualEquivariantSmoothSymplecticJet

/-! A genuine simultaneous first jet along the original common
coisotropic embeddings. Construct the initial comparison, average
over the same entire compact group, and correct the measured
symplectic defect. No initial tangent comparison is assumed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
noncomputable section
open Set Function Bundle Topology MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {D G W Z E M F N : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [IsManifold 𝓘(ℝ,W) ∞ Z] [FiniteDimensional ℝ W] [T2Space Z] [SecondCountableTopology Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [FiniteDimensional ℝ F]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- In the true original marked tangent bundles, construct one
smooth, whole-group equivariant, fibrewise bijective symplectic
family inducing the original map on the tangent of the common base.
Only the original marked embeds, form data, and action are given.
This is the first-jet component, not an ambient neighborhood map. -/
theorem exists_actual_original_equivariant_symplectic_firstJet
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (hi₀ : IsSmoothEmbedding (E:=E) (F:=W) (i₀ : Z→M))
    (hi₁ : IsSmoothEmbedding (E:=F) (F:=W) (i₁ : Z→N))
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hω₀ : b₀.IsSymplectic ω₀) (hω₁ : b₁.IsSymplectic ω₁)
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form)
    (hc : ActualMarkedCoisotropic i₀ ω₀) (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ A : Z→E→L[ℝ]F,
      ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ A) ∧
      ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ A ∧
      ∀ z : Z, Bijective (A z) ∧
        (∀ w : W, A z (actualMarkedEmbeddingJet i₀ z w) = actualMarkedEmbeddingJet i₁ z w) ∧
        ∀ v w : E, Form.eval₂ ω₁.form (i₁ z) (A z v) (A z w) = Form.eval₂ ω₀.form (i₀ z) v w := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ,D) ∞
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨L,hL,hLcross⟩ :=
    exists_actual_original_smooth_mixedComparison i₀ i₁ ω₀ ω₁ hi₀ hi₁ hCommon
  let ν := actualMarkedUnitHaar G
  letI : IsProbabilityMeasure ν := ⟨actual_markedUnitHaar_univ⟩
  let B := actualMarkedHaarAveragedLinear a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν
  have hSmooth : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ B) :=
    actual_markedHaarAverageTotal_contMDiff a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν
      actual_markedUnitHaar_univ
  have hCov : ActualMarkedLinearCovariance a b₀ b₁ i₀ i₁ B := by
    intro g z v
    exact actual_markedUnitHaarAverage_covariance a b₀ b₁ i₀ i₁ L he₀ he₁ hL g z v
  have hCross : ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ B :=
    actual_markedUnitHaarAveragedLinear_crossExtension a b₀ b₁ i₀ i₁ L he₀ he₁ hL
      ω₀ ω₁ hω₀ hω₁ hLcross
  exact ⟨actualMarkedCorrectedLinear i₀ i₁ ω₀ ω₁ B hCross,
    actual_markedCorrectedLinear_smooth_equivariant_symplectic
      a b₀ b₁ i₀ i₁ he₀ he₁ ω₀ ω₁ hω₀ hω₁ B hCross hCov hSmooth hc hDim⟩

#print axioms exists_actual_original_equivariant_symplectic_firstJet
end CannasHarness.Smooth.Ch30ActualMarkedBundles

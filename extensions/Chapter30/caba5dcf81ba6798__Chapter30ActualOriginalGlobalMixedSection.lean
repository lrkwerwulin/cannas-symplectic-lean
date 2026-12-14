import CannasHarness.Chapter30ActualOriginalLocalMixedSection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Construct the initial genuine smooth marked mixed map: exact
local sections, a real smooth partition subordinate to their
actual open cover, actual locally finite summation in each
native Hom fibre, and smooth evaluation of that section.
No equivariance or full symplecticity is claimed for this map. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Bundle Topology Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles

variable {W Z E M F N : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,W) ∞ Z] [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
  [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space Z]
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)
local notation "IL" => 𝓘(ℝ,E→L[ℝ]F)

/-- The initial comparison is a genuine globally smooth
Hom section, not an assumed fibrewise choice. The actual
smooth partition and actual weighted fibre sum are produced
here on the original common base, which need not be compact. -/
theorem exists_actual_original_smooth_mixedHomSection [SigmaCompactSpace Z]
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hi₀ : ∀ z, Injective (actualMarkedEmbeddingJet i₀ z))
    (hi₁ : ∀ z, Injective (actualMarkedEmbeddingJet i₁ z))
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form) :
    ∃ L : Z→E→L[ℝ]F,
      ContMDiff IZ ((IZ).prod IL) ∞ (actualMarkedHomSection i₀ i₁ L) ∧
      ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L := by
  classical
  have hLoc (z₀ : Z) :
      ∃ U : Set Z, IsOpen U ∧ z₀ ∈ U ∧ ∃ L : Z→E→L[ℝ]F,
        ContMDiffOn IZ ((IZ).prod IL) ∞ (actualMarkedHomSection i₀ i₁ L) U ∧
        ∀ z ∈ U, ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z (L z) :=
    exists_actual_original_local_mixedSection i₀ i₁ ω₀ ω₁ hCommon z₀ (hi₀ z₀) (hi₁ z₀)
  choose U hOpen hHere L hL hP using hLoc
  have hCover : (univ : Set Z) ⊆ ⋃ z, U z := fun z _ ↦ mem_iUnion_of_mem z (hHere z)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IZ isClosed_univ U hOpen hCover
  let V := ActualMarkedHomFiber i₀ i₁
  let t (j : Z) (z : Z) : V z := ρ j z • L j z
  have hSmooth (j : Z) : ContMDiff IZ ((IZ).prod IL) ∞
      (fun z ↦ (⟨z,t j z⟩ : ActualMarkedHomBundle i₀ i₁)) :=
    ContMDiffOn.smul_section_of_tsupport (ρ j).contMDiff.contMDiffOn (hOpen j) (hρ j) (hL j)
  have hFinite : LocallyFinite fun j : Z ↦ {z | t j z ≠ 0} :=
    ρ.locallyFinite.subset (fun _ _ hz ↦ mem_support.mpr (left_ne_zero_of_smul hz))
  let S (z : Z) : V z := ∑ᶠ j, t j z
  have hS : ContMDiff IZ ((IZ).prod IL) ∞
      (fun z ↦ (⟨z,S z⟩ : ActualMarkedHomBundle i₀ i₁)) :=
    ContMDiff.finsum_section_of_locallyFinite hFinite hSmooth
  have hEach (z : Z) : ActualMarkedCrossPoint i₀ i₁ ω₀ ω₁ z (S z) := by
    have hC := actual_markedCrossPoint_convex i₀ i₁ ω₀ ω₁ z
    exact hC.finsum_mem (fun j ↦ ρ.nonneg j z) (ρ.sum_eq_one (mem_univ z))
      (fun j hj ↦ hP j z (hρ j (subset_closure (mem_support.mpr hj))))
  exact ⟨fun z ↦ S z,hS,⟨fun z ↦ (hEach z).1,fun z ↦ (hEach z).2⟩⟩

/-- The actual original two marked embeddings admit a genuinely
smooth mixed comparison. Hausdorff and second countable are
explicit; compactness of the common manifold is not required. -/
theorem exists_actual_original_smooth_mixedComparison [SecondCountableTopology Z]
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯)
    (ω₀ : SymplecticForm E M) (ω₁ : SymplecticForm F N)
    (hi₀ : IsSmoothEmbedding (E:=E) (F:=W) (i₀ : Z→M))
    (hi₁ : IsSmoothEmbedding (E:=F) (F:=W) (i₁ : Z→N))
    (hCommon : Form.pullback (E:=W) (F:=E) i₀ ω₀.form = Form.pullback (E:=W) (F:=F) i₁ ω₁.form) :
    ∃ L : Z→E→L[ℝ]F,
      ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L) ∧
      ActualMarkedCrossExtension i₀ i₁ ω₀ ω₁ L := by
  letI : LocallyCompactSpace Z := ChartedSpace.locallyCompactSpace W Z
  letI : SigmaCompactSpace Z := inferInstance
  obtain ⟨L,hL,hCross⟩ := exists_actual_original_smooth_mixedHomSection i₀ i₁ ω₀ ω₁ hi₀.1.2 hi₁.1.2 hCommon
  exact ⟨L,actual_markedHomSection_smooth_evaluation i₀ i₁ L hL,hCross⟩

#print axioms exists_actual_original_smooth_mixedHomSection
#print axioms exists_actual_original_smooth_mixedComparison
end CannasHarness.Smooth.Ch30ActualMarkedBundles

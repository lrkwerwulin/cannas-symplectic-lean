import CannasHarness.Chapter25ActualHopfNativeFibreProduct

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace
local notation "IT" => 𝓘(ℝ,Fin 3 → ℝ)
local notation "IJ" => ModelWithCorners.prod IT 𝓘(ℝ,ℝ)
private abbrev RawHopfPair := {p : HopfS3 × HopfS3 // actualHopfRound p.1 = actualHopfRound p.2}
local instance : ChartedSpace (ModelProd (Fin 3 → ℝ) ℝ) RawHopfPair :=
  actualHopfFibrePairChartedSpace

theorem rawOriginalHopfPrincipalActionGraph :
    ∃ D : Diffeomorph IJ IJ (HopfS3 × RadianGroup)
          RawHopfPair ∞,
      (∀ z g, (D (z,g)).val = (z,rotate g z)) ∧
      (∀ p : RawHopfPair, D.symm p = (p.val.1,actualHopfDivision p.val)) :=
  ⟨actualHopfFibrePairDiffeomorph,actualHopfFibrePairDiffeomorph_val,
    actualHopfFibrePairDiffeomorph_inverse⟩

theorem rawOriginalHopfFibrePairProjectsAndDetectsSmoothness
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
    (IN : ModelWithCorners ℝ EN HN)
    (f : N → RawHopfPair) :
    ContMDiff IN IJ ∞ f ↔
      ContMDiff IN IT ∞ (fun x => (f x).val.1) ∧
      ContMDiff IN IT ∞ (fun x => (f x).val.2) :=
  actualHopfFibrePair_contMDiff_iff IN f

#print axioms rawOriginalHopfPrincipalActionGraph
#print axioms rawOriginalHopfFibrePairProjectsAndDetectsSmoothness

import CannasHarness.Chapter13SymplecticAdaptedFrames

/-! # The actual structure-group reduction in Cannas §13.1
The old statement is proved with actual native smooth frame charts and
actual transition operators. A nonempty base supplies the reference model
form. Alternatively the customary fixed symplectic model removes that
base convention, including the empty-base case. The raw old type without
either convention is not silently claimed for an arbitrary odd model.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleSymplecticReduction
open Ch13Bundle Ch13RawTwoFormPairing Ch13SymplecticAdaptedFrames Ch13SymplecticAtlasToForm
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

/-- The printed reduction characterization for the same actual smooth
real vector bundle, with the nonempty-base convention explicit. -/
theorem bundleSymplecticReduction [Nonempty M] :
    bundleSymplecticReductionStatement (E := E) (F := F) B := by
  constructor
  · rintro ⟨w⟩
    exact exists_standard_and_atlas B w
  · rintro ⟨std,hstd,hatlas⟩
    exact symplecticForm_of_frameAtlas B std hstd hatlas

/-- With the usual fixed symplectic model the full equivalence also holds
on an empty base. Smooth adapted frames are still constructed, not assumed. -/
theorem bundleSymplecticReduction_of_modelForm (std0 : TwoForm F)
    (hstd0 : ∀ u : F, (∀ v : F, std0 ![u,v] = 0) → u = 0) :
    bundleSymplecticReductionStatement (E := E) (F := F) B := by
  constructor
  · rintro ⟨w⟩
    exact ⟨std0,hstd0,symplecticFrameAtlas B w std0 hstd0⟩
  · rintro ⟨std,hstd,hatlas⟩
    exact symplecticForm_of_frameAtlas B std hstd hatlas

#print axioms bundleSymplecticReduction
#print axioms bundleSymplecticReduction_of_modelForm
end CannasHarness.Smooth.Ch13BundleSymplecticReduction

import CannasHarness.Chapter13BundleCompatibleFromSymplectic
import CannasHarness.Chapter13BundleSymplecticFromComplex

/-! # Cannas §13.1: symplectic and complex vector-bundle structures
Actual real smooth bundles in both directions. The finite-dimensional
base model is the textbook standing manifold convention, omitted from
the earlier more general statement interface. No metric/gluing/root or
local compatible structure is a hypothesis of the final theorem. -/
set_option autoImplicit false
noncomputable section
open Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13BundleCompatibilityComplete
open Ch13Bundle Ch13BundleCompatibleFromSymplectic Ch13BundleSymplecticFromComplex
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [SecondCountableTopology M]
variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [IsManifold 𝓘(ℝ,E) ∞ M] [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

/-- Both directions of the printed last sentence of the second bullet,
print74/PDF82:b007, with compatible structures on the original fibers. -/
theorem bundleCompatibleStructures : bundleCompatibleStructuresStatement (E := E) (F := F) B :=
  ⟨symplecticBundle_compatibleComplex B,complexBundle_compatibleSymplectic B⟩

/-- The underlying real smooth bundle admits symplectic structure exactly
when it admits a smooth fiberwise complex structure. -/
theorem symplectic_iff_complex :
    Nonempty (SymplecticVectorBundle (E := E) (F := F) B) ↔
      Nonempty (BundleComplexStructure (E := E) (F := F) B) := by
  constructor
  · rintro ⟨w⟩
    obtain ⟨J,_⟩ := (bundleCompatibleStructures B).1 w
    exact ⟨J⟩
  · rintro ⟨J⟩
    obtain ⟨w,_⟩ := (bundleCompatibleStructures B).2 J
    exact ⟨w⟩

end CannasHarness.Smooth.Ch13BundleCompatibilityComplete

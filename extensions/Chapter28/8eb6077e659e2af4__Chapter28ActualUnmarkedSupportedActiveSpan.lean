import CannasHarness.Chapter28ActualUnmarkedPrimitiveConditionalSupports
import CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualUnmarkedSupportedActiveSpan
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Chapter28ActualUnmarkedPrimitiveBochner
open CannasHarness.Chapter28ActualOriginalActiveFaceStabilizerRankBound
open CannasHarness.Chapter28ActualFiniteActiveFaceDirection
open CannasHarness.Chapter29FiniteFacetSupportPolar

variable {K N F : Type} [Fintype K] [Fintype N]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "D★" => (D →L[ℝ] ℝ)

/-- The original intrinsic primitive columns span precisely the
ray directions of the actual full ambient period lift, as a real
linear subspace. This comes from the commuting real/integer
inverse coordinates, not from a basis of active book normals. -/
theorem actualUnmarkedPrimitiveCharacterColumns_span_fullLine
    {H : Subgroup G} {φ : K → H →ₜ* Circle} (L : ActualUnmarkedCharacterPeriodLattice H φ) :
    Submodule.span ℝ (range (fun k ↦ realIntegerLatticePoint (actualUnmarkedPrimitiveCharacterColumn L k))) =
      fullRealLineSpace (actualTorusClosedLift H) := by
  rw [← Fintype.range_linearCombination]
  change (actualIntegerArrayRealMap (actualUnmarkedPrimitiveCharacterColumn L)).range =
    ActualUnmarkedFullLine H
  rw [actualUnmarkedPrimitiveCharacterColumn_realMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),Submodule.range_subtype]

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientLie : LieGroup 𝓘(ℝ,D) ∞ G := standardCircleProductLieGroup N

/-- The actual primitive support in native Lie coordinates is a
support of the literal book polytope at the actual point, in
exactly the realification of that same original integer column.
Consequently it belongs to the span of the actual tight rows. -/
theorem actualOriginalUnmarkedSupportedColumn_mem_bookActiveSpan
    (ψ : SmoothAction D G E M) (p : M) (μ : M → D★)
    {φ : K → ψ.stabilizer p →ₜ* Circle} (L : ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ)
    (ν : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) = finiteHalfspacePolytope ν bound rows)
    (k : K)
    (hSupport : ∀ q : M, μ q (actualUnmarkedPrimitiveAmbientVelocity (actualUnmarkedPrimitiveCharacterColumn L) k) ≤
      μ p (actualUnmarkedPrimitiveAmbientVelocity (actualUnmarkedPrimitiveCharacterColumn L) k)) :
    realIntegerLatticePoint (actualUnmarkedPrimitiveCharacterColumn L k) ∈
      actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p) := by
  have hp : actualOriginalActiveFaceMoment μ p ∈ finiteHalfspacePolytope ν bound rows :=
    hImage ▸ mem_range_self p
  apply nativeFinite_support_mem_active_span ν bound rows (actualOriginalActiveFaceMoment μ p) hp
  intro y hy
  rw [← hImage] at hy
  obtain ⟨q,rfl⟩ := hy
  exact hSupport q

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual book active span equals the full original stabilizer line
space once its own intrinsic primitive directions are known
supporting. Neither a basis of the finite active rows nor any
initial ambient integer mark is needed. -/
theorem actualOriginalUnmarkedSupportedActiveSpan_eq_fullLine
    (ψ : SmoothAction D G E M) (p : M) (Ω : SymplecticForm E M) (μ : M → D★)
    (hμ : IsMomentMap ψ Ω μ)
    {φ : K → ψ.stabilizer p →ₜ* Circle} (L : ActualUnmarkedCharacterPeriodLattice (ψ.stabilizer p) φ)
    (ν : F → (N → ℝ)) (bound : F → ℝ) (rows : Finset F)
    (hImage : range (actualOriginalActiveFaceMoment μ) = finiteHalfspacePolytope ν bound rows)
    (hSupport : ∀ (k : K) (q : M),
      μ q (actualUnmarkedPrimitiveAmbientVelocity (actualUnmarkedPrimitiveCharacterColumn L) k) ≤
        μ p (actualUnmarkedPrimitiveAmbientVelocity (actualUnmarkedPrimitiveCharacterColumn L) k)) :
    actualFiniteActiveNormalSpan ν bound rows (actualOriginalActiveFaceMoment μ p) =
      fullRealLineSpace (actualTorusClosedLift (ψ.stabilizer p)) := by
  refine le_antisymm (actualOriginalFiniteActiveNormalSpan_le_fullStabilizer ψ p Ω μ hμ ν bound rows hImage) ?_
  rw [← actualUnmarkedPrimitiveCharacterColumns_span_fullLine L]
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact actualOriginalUnmarkedSupportedColumn_mem_bookActiveSpan ψ p μ L ν bound rows hImage k (hSupport k)

#print axioms actualUnmarkedPrimitiveCharacterColumns_span_fullLine
#print axioms actualOriginalUnmarkedSupportedColumn_mem_bookActiveSpan
#print axioms actualOriginalUnmarkedSupportedActiveSpan_eq_fullLine
end CannasHarness.Chapter28ActualUnmarkedSupportedActiveSpan

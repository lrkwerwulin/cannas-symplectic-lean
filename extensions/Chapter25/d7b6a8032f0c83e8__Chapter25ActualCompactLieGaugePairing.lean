import CannasHarness.Chapter25ActualIdentityTangentAdjoint
import CannasHarness.Chapter28ActualWholeHaarSliceMetric

/-! Cannas §25.3 b004: a compact structure group supplies the
required positive continuous pairing on its genuine identity tangent
space by averaging an actual seed pairing over the entire group.
For the older oriented surface wedge, this supplies its missing
Ad-invariance input; it does not re-prove global gauge curvature. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Manifold Function MeasureTheory
open scoped ContDiff Manifold
open LinearMap (BilinForm)

namespace CannasHarness.Smooth.Ch25CompactAdjoint

open Chapter28ActualCompactFullHaarProjection Chapter28ActualStockHaarSliceMetric
  Chapter28ActualWholeHaarSliceMetric

variable {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]

local notation "I₀" => 𝓘(ℝ,D)
local instance compactLieBorel : MeasurableSpace G := borel G
local instance compactLieBorelSpace : BorelSpace G := ⟨rfl⟩

/-- Entire compact structure group, with its own Borel structure and
Haar measure normalized to total mass one. -/
def compactLieGaugeHaar : Measure G :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) I₀ ∞
  actualCompactWholeHaar (H := G)

omit [FiniteDimensional ℝ D] in
theorem compactLieGaugeHaar_univ : compactLieGaugeHaar (D := D) (G := G) Set.univ = 1 := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) I₀ ∞
  exact measure_univ (μ := actualCompactWholeHaar (H := G))

/-- Curried continuous bilinear pairing of the type consumed by the
existing principal-bundle and gauge integration developments. -/
def compactLieGaugeAverage (B : BilinForm ℝ D) : D →L[ℝ] D →L[ℝ] ℝ :=
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) I₀ ∞
  let κ := actualWholeHaarSliceMetric (identityTangentAdRep (D := D) (G := G))
    identityTangentAdRep_continuous B
  (LinearMap.toContinuousLinearMap.toLinearMap.comp κ).toContinuousLinearMap

theorem compactLieGaugeAverage_apply (B : BilinForm ℝ D) (x y : D) :
    compactLieGaugeAverage (G := G) B x y =
      ∫ g : G, B (adjointAtOne (D := D) g⁻¹ x) (adjointAtOne (D := D) g⁻¹ y)
        ∂(compactLieGaugeHaar (D := D)) := rfl

theorem compactLieGaugeAverage_properties (B : BilinForm ℝ D)
    (hSym : ∀ x y, B x y = B y x)
    (hPos : ∀ x : D, x ≠ 0 → 0 < B x x) :
    let κ := compactLieGaugeAverage (G := G) B
    (∀ x y, κ x y = κ y x) ∧
    (∀ x : D, x ≠ 0 → 0 < κ x x) ∧
    (∀ (g : G) (x y : D), κ (adjointAtOne (D := D) g x)
      (adjointAtOne (D := D) g y) = κ x y) := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup (G := G) I₀ ∞
  exact actualWholeHaarSliceMetric_properties
    (identityTangentAdRep (D := D) (G := G)) identityTangentAdRep_continuous B hSym hPos

/-- A basis supplies the seed; no positive inner product or
invariant representation data is assumed in the compact case. -/
def compactLieGaugePairing : D →L[ℝ] D →L[ℝ] ℝ :=
  compactLieGaugeAverage (G := G) (actualSliceBasisDot (Module.finBasis ℝ D))

theorem compactLieGaugePairing_properties :
    let κ := compactLieGaugePairing (D := D) (G := G)
    (∀ x y, κ x y = κ y x) ∧ (∀ x : D, x ≠ 0 → 0 < κ x x) ∧
    (∀ (g : G) (x y : D), κ (adjointAtOne (D := D) g x)
      (adjointAtOne (D := D) g y) = κ x y) :=
  compactLieGaugeAverage_properties _ (actualSliceBasisDot_symmetric _)
    (actualSliceBasisDot_positive _)

theorem compactLieGaugePairing_nondegenerate (x : D)
    (h : ∀ y : D, compactLieGaugePairing (G := G) x y = 0) : x = 0 := by
  by_contra hx
  exact (ne_of_gt ((compactLieGaugePairing_properties (D := D) (G := G)).2.1 x hx)) (h x)

/-- In the local gauge law, the same point may use any transition
element. The two contracted wedge coefficients agree simultaneously;
no constancy of the transition map is used. -/
theorem compactLieGaugePairing_frameWedge (g : G) (a₀ a₁ b₀ b₁ : D) :
    let κ := compactLieGaugePairing (D := D) (G := G)
    κ (adjointAtOne (D := D) g a₀) (adjointAtOne (D := D) g b₁) -
      κ (adjointAtOne (D := D) g a₁) (adjointAtOne (D := D) g b₀) =
      κ a₀ b₁ - κ a₁ b₀ := by
  dsimp only
  rw [(compactLieGaugePairing_properties (D := D) (G := G)).2.2,
    (compactLieGaugePairing_properties (D := D) (G := G)).2.2]

#print axioms compactLieGaugeHaar_univ
#print axioms compactLieGaugeAverage_apply
#print axioms compactLieGaugeAverage_properties
#print axioms compactLieGaugePairing_properties
#print axioms compactLieGaugePairing_nondegenerate
#print axioms compactLieGaugePairing_frameWedge
end CannasHarness.Smooth.Ch25CompactAdjoint


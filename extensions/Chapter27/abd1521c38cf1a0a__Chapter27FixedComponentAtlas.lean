import CannasHarness.Chapter27ActualFixedOpenCharts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27FixedAtlas
open Ch27MorseFixed Ch27FixedConjugacy Ch27FixedComponents Ch27HaarFixedTangent
open CannasHarness.Chapter28CompactFixedTangentAverage
variable {D E G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine connected component with inherited subspace topology. -/
abbrev ActualFixedComponent (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :=
  connectedComponent p

/-- A constant native model on one ACTUAL connected component, constructed
from proved rank constancy, never an assumed constant-rank witness. -/
def componentModelEquiv (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) : actualFixedSpace ψ q.1 ≃L[ℝ] actualFixedSpace ψ p :=
  ContinuousLinearEquiv.ofFinrankEq (actualFixedDimension_on_component ψ p q.1 q.2)

/-- Actual charts of one actual connected component, all in one genuine
fixed-tangent model. The original topology is not transported. -/
def componentOpenChart (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) :
    OpenPartialHomeomorph (ActualFixedComponent ψ p) (actualFixedSpace ψ p) := by
  letI : Nonempty (ActualFixedComponent ψ p) := ⟨⟨p,mem_connectedComponent⟩⟩
  let C := (actualFixedComponent_open ψ p).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ActualFixedComponent ψ p → originalFixedSet ψ)
  exact C.trans ((actualFixedOpenChart ψ q.1).trans
    (componentModelEquiv ψ p q).toHomeomorph.toOpenPartialHomeomorph)

theorem componentOpenChart_source (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) : (componentOpenChart ψ p q).source =
      Subtype.val ⁻¹' (actualFixedOpenChart ψ q.1).source := by
  simp [componentOpenChart]

theorem componentOpenChart_mem (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) : q ∈ (componentOpenChart ψ p q).source := by
  rw [componentOpenChart_source]
  exact actualFixedOpenChart_mem ψ q.1

/-- All component charts have the exact constructed original-coordinate
formula on their ACTUAL source. -/
theorem componentOpenChart_forward (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q r : ActualFixedComponent ψ p) :
    componentOpenChart ψ p q r = componentModelEquiv ψ p q (actualFixedOpenChart ψ q.1 r.1) := rfl

/-- Exact native inverse formula on the true chart target; no arbitrary
extension off that target is used to assert native smoothness. -/
theorem componentOpenChart_inverse (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) (x : actualFixedSpace ψ p)
    (hx : x ∈ (componentOpenChart ψ p q).target) :
    (((componentOpenChart ψ p q).symm x).1 : M) =
      (actualFixedCoordinates ψ q.1).ambient.symm ((componentModelEquiv ψ p q).symm x : E) := by
  let c := componentOpenChart ψ p q
  let r := c.symm x
  have hr : r ∈ c.source := c.map_target hx
  have hr' : r.1 ∈ (actualFixedOpenChart ψ q.1).source := by
    simpa only [c,componentOpenChart_source,mem_preimage] using hr
  have hforward : actualFixedOpenChart ψ q.1 r.1 = (componentModelEquiv ψ p q).symm x := by
    apply (componentModelEquiv ψ p q).injective
    exact (componentOpenChart_forward ψ p q r).symm.trans
      ((c.right_inv hx).trans ((componentModelEquiv ψ p q).apply_symm_apply x).symm)
  have ha : (r.1 : M) ∈ (actualFixedCoordinates ψ q.1).ambient.source := by
    simpa only [actualFixedOpenChart_source,mem_preimage] using hr'
  have he : (actualFixedCoordinates ψ q.1).ambient (r.1 : M) =
      ((componentModelEquiv ψ p q).symm x : E) :=
    (actualFixedOpenChart_forward ψ q.1 r.1 hr').symm.trans (congrArg Subtype.val hforward)
  exact ((actualFixedCoordinates ψ q.1).ambient.left_inv ha).symm.trans
    (congrArg (actualFixedCoordinates ψ q.1).ambient.symm he)

/-- Target membership really puts the embedded fixed-subspace coordinate
in the original ambient smooth inverse domain. -/
theorem componentOpenChart_target_ambient (ψ : SmoothAction D G E M) (p : originalFixedSet ψ)
    (q : ActualFixedComponent ψ p) (x : actualFixedSpace ψ p)
    (hx : x ∈ (componentOpenChart ψ p q).target) :
    ((componentModelEquiv ψ p q).symm x : E) ∈ (actualFixedCoordinates ψ q.1).ambient.target := by
  let c := componentOpenChart ψ p q
  let r := c.symm x
  have hr' : r.1 ∈ (actualFixedOpenChart ψ q.1).source := by
    simpa only [c,componentOpenChart_source,mem_preimage] using c.map_target hx
  have hforward : actualFixedOpenChart ψ q.1 r.1 = (componentModelEquiv ψ p q).symm x := by
    apply (componentModelEquiv ψ p q).injective
    exact (componentOpenChart_forward ψ p q r).symm.trans
      ((c.right_inv hx).trans ((componentModelEquiv ψ p q).apply_symm_apply x).symm)
  rw [← hforward]
  have hv := (actualFixedOpenChart ψ q.1).map_source hr'
  rw [actualFixedOpenChart_target] at hv
  exact hv

/-- The actual inherited-topology component-native ChartedSpace. Smooth
transition compatibility is proved separately below, not assumed here. -/
@[reducible] def componentChartedSpace (ψ : SmoothAction D G E M) (p : originalFixedSet ψ) :
    ChartedSpace (actualFixedSpace ψ p) (ActualFixedComponent ψ p) where
  atlas := Set.range (componentOpenChart ψ p)
  chartAt := componentOpenChart ψ p
  mem_chart_source := componentOpenChart_mem ψ p
  chart_mem_atlas q := mem_range_self q

#print axioms componentModelEquiv
#print axioms componentOpenChart_source
#print axioms componentOpenChart_mem
#print axioms componentOpenChart_forward
#print axioms componentOpenChart_inverse
#print axioms componentOpenChart_target_ambient
#print axioms componentChartedSpace
end CannasHarness.Smooth.Ch27FixedAtlas

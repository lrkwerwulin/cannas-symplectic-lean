import CannasHarness.Chapter28ActualBookCircleOrderStrata
import CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
import CannasHarness.Chapter28NativeCyclicStratumOverlaps
import CannasHarness.Chapter28NativeCyclicStratumWindowManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2250000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction
open CannasHarness.Chapter28ActualBookCircleOrderDivisibility
open CannasHarness.Chapter28ActualBookCircleOrderStrata
open CannasHarness.Chapter28ActualBookRationalPhaseJetRigidity
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets
open CannasHarness.Chapter28NativeCyclicStratumOverlaps
open CannasHarness.Chapter28NativeCyclicStratumWindowManifold

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "D" => (Fin n → ℝ)
local notation "IT" => 𝓘(ℝ,D)

/-- This is the very reciprocal phase used to detect the order-m
stratum, in the already verified native rational clock action. -/
theorem actualBookRationalOrbitMap_fixed_eq_orderFixedSet (z : Fin n → ℤ) (m : ℕ) :
    {q : M | actualBookRationalOrbitMap z 1 m q = q} = actualBookCircleOrderFixedSet (M:=M) z m := by
  ext q
  simp only [mem_setOf_eq,actualBookRationalOrbitMap,actualBookRationalPhase,actualBookRationalClock,
    actualBookCircleOrderFixedSet,actualBookCircleRestrictedAction,Int.cast_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local notation "S" => actualBookCircleProperOrderSet (M:=M)

abbrev ActualBookProperOrderLinearModel (z : Fin n → ℤ) (m : ℕ) (p : S z m) : Submodule ℝ E :=
  nativeCyclicStratumModel (E:=E) (actualBookRationalOrbitMap z 1 m) (p:M)

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M] [CompleteSpace E]
  [T2Space M] [CompactSpace M]

/-- The actual order-m subtype in the original M has the genuine
embeddable native chart through each original point p. The exact
open exclusion is derived from the original compact action. No
extra chart, effectivity or connectedness is assumed. -/
theorem exists_actualBookCircleProperOrderNativeChart (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : S z m) :
    Nonempty (ActualCyclicStratumChart (E:=E) (S z m) (actualBookRationalOrbitMap z 1 m) p) := by
  obtain ⟨_,_,h⟩ := exists_actualBookCircleProperOrderSet_open_window z hAct
  obtain ⟨U,hU,hp,_,hEq⟩ := h m hm p p.property
  refine exists_actualCyclicStratumChart (S z m) (actualBookRationalOrbitMap z 1 m)
    (actualBookRationalOrbitMap_contMDiff z 1 m hAct) m hm
    (actualBookRationalOrbitMap_iterate (M:=M) z 1 m hm) p U hU hp ?_
  rw [actualBookRationalOrbitMap_fixed_eq_orderFixedSet z m]
  exact hEq

/-- The covering family of genuine native local manifolds on the
original proper order-m subtype, with native smooth inclusions and
all true pairwise model transitions. Models are certified pointwise;
this does not posit a single model across all order-m components. -/
theorem exists_actualBookCircleProperOrderNativeLocalAtlas (z : Fin n → ℤ) (m : ℕ) (hm : 0<m)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ∃ A : (p : S z m) → ActualCyclicStratumChart (E:=E) (S z m) (actualBookRationalOrbitMap z 1 m) p,
      (∀ p, p ∈ (A p).chart.source) ∧
      (∀ p, letI := cyclicStratumWindowChartedSpace (A p)
        IsManifold 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z m p) ∞ (A p).chart.source ∧
        ContMDiff 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z m p) IE ∞
          (fun q : (A p).chart.source ↦ ((q:S z m):M))) ∧
      (∀ p q,
        ContMDiffOn 𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z m p)
          𝓘(ℝ,ActualBookProperOrderLinearModel (E:=E) z m q) ∞
          (cyclicStratumTransition (A p) (A q)) (cyclicStratumTransition (A p) (A q)).source) := by
  let A (p : S z m) := Classical.choice (exists_actualBookCircleProperOrderNativeChart z m hm hAct p)
  refine ⟨A,(fun p ↦ (A p).center_chart),?_,?_⟩
  · intro p
    exact ⟨cyclicStratumWindow_isManifold (A p),cyclicStratumWindow_inclusion_contMDiff (A p)⟩
  · exact fun p q ↦ cyclicStratumTransition_contMDiffOn (A p) (A q)

#print axioms actualBookRationalOrbitMap_fixed_eq_orderFixedSet
#print axioms exists_actualBookCircleProperOrderNativeChart
#print axioms exists_actualBookCircleProperOrderNativeLocalAtlas
end CannasHarness.Chapter28ActualBookCircleProperOrderNativeAtlas

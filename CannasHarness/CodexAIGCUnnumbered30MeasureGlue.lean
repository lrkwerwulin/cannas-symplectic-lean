import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Disjointed

/-! A countable measurable cover glues compatible ambient measures. Apply
this to chart measures extended by zero to the quotient's Borel space. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function
namespace CannasHarness.Delzant

variable {X : Type*} [MeasurableSpace X]

/-- Sum chart measures only on the canonical disjoint refinement. -/
def ch30GlueMeasures (U : ℕ → Set X) (μ : ℕ → Measure X) : Measure X :=
  Measure.sum (fun i => (μ i).restrict (disjointed U i))

private theorem ch30Measure_eq_tsum_inter_disjointed
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i)) (hcov : ⋃ i, U i = univ)
    (μ : Measure X) {s : Set X} (hs : MeasurableSet s) :
    μ s = ∑' i, μ (s ∩ disjointed U i) := by
  have he : (⋃ i, s ∩ disjointed U i) = s := by
    rw [← inter_iUnion, iUnion_disjointed, hcov, inter_univ]
  have hd : Pairwise (Disjoint on (fun i => s ∩ disjointed U i)) := by
    intro i j hij
    exact (disjoint_disjointed U hij).mono inter_subset_right inter_subset_right
  conv_lhs => rw [← he]
  exact measure_iUnion hd (fun i => hs.inter (MeasurableSet.disjointed hU i))

/-- The glued measure recovers each original chart measure on its chart,
provided the two ambient restrictions agree on every overlap. -/
theorem ch30GlueMeasures_restrict
    (U : ℕ → Set X) (μ : ℕ → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcov : ⋃ i, U i = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j))
    (j : ℕ) :
    (ch30GlueMeasures U μ).restrict (U j) = (μ j).restrict (U j) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsj : MeasurableSet (s ∩ U j) := hs.inter (hU j)
  rw [ch30GlueMeasures, Measure.sum_apply _ hsj,
    ch30Measure_eq_tsum_inter_disjointed U hU hcov (μ j) hsj]
  apply tsum_congr
  intro i
  rw [Measure.restrict_apply hsj]
  let t := (s ∩ U j) ∩ disjointed U i
  have ht : MeasurableSet t := hsj.inter (MeasurableSet.disjointed hU i)
  have hsub : t ⊆ U i ∩ U j :=
    fun _ hx => ⟨disjointed_subset U i hx.2, hx.1.2⟩
  have he := congrArg (fun ν : Measure X => ν t) (hcompat i j)
  simpa only [Measure.restrict_apply ht, inter_eq_left.mpr hsub] using he

/-- A countable measurable cover detects equality of arbitrary measures,
with no local finiteness or sigma-finiteness assumptions. -/
theorem ch30Measure_ext_of_restrict_cover
    (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i)) (hcov : ⋃ i, U i = univ)
    {μ ν : Measure X} (h : ∀ i, μ.restrict (U i) = ν.restrict (U i)) : μ = ν := by
  ext s hs
  rw [ch30Measure_eq_tsum_inter_disjointed U hU hcov μ hs,
    ch30Measure_eq_tsum_inter_disjointed U hU hcov ν hs]
  apply tsum_congr
  intro i
  let t := s ∩ disjointed U i
  have ht : MeasurableSet t := hs.inter (MeasurableSet.disjointed hU i)
  have hsub : t ⊆ U i := inter_subset_right.trans (disjointed_subset U i)
  have he := congrArg (fun ξ : Measure X => ξ t) (h i)
  simpa only [Measure.restrict_apply ht, inter_eq_left.mpr hsub] using he

/-- Compatible local measures have a unique global gluing. -/
theorem ch30GlueMeasures_existsUnique
    (U : ℕ → Set X) (μ : ℕ → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcov : ⋃ i, U i = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! ν : Measure X, ∀ j, ν.restrict (U j) = (μ j).restrict (U j) := by
  refine ⟨ch30GlueMeasures U μ, ch30GlueMeasures_restrict U μ hU hcov hcompat, ?_⟩
  intro ν hν
  exact ch30Measure_ext_of_restrict_cover U hU hcov fun i =>
    (hν i).trans (ch30GlueMeasures_restrict U μ hU hcov hcompat i).symm

/-- Finite and arbitrary nonempty countable chart indices can be used
directly; repetitions in the enumeration do not change the gluing. -/
theorem ch30GlueMeasures_existsUnique_countable {ι : Type*} [Countable ι] [Nonempty ι]
    (U : ι → Set X) (μ : ι → Measure X)
    (hU : ∀ i, MeasurableSet (U i)) (hcov : ⋃ i, U i = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! ν : Measure X, ∀ j, ν.restrict (U j) = (μ j).restrict (U j) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  have hc : ⋃ i, U (f i) = univ :=
    (iUnion_congr_of_surjective f hf fun _ => rfl).trans hcov
  obtain ⟨ν, hν, hνu⟩ := ch30GlueMeasures_existsUnique (U ∘ f) (μ ∘ f)
    (fun i => hU (f i)) hc (fun i j => hcompat (f i) (f j))
  refine ⟨ν, ?_, fun ν' hν' => hνu ν' (fun i => hν' (f i))⟩
  intro j
  obtain ⟨i, rfl⟩ := hf j
  exact hν i

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30GlueMeasures
#print axioms CannasHarness.Delzant.ch30GlueMeasures_restrict
#print axioms CannasHarness.Delzant.ch30Measure_ext_of_restrict_cover
#print axioms CannasHarness.Delzant.ch30GlueMeasures_existsUnique
#print axioms CannasHarness.Delzant.ch30GlueMeasures_existsUnique_countable

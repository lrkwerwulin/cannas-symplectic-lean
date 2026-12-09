import CannasHarness.CodexAIGCUnnumbered30MeasureGlue
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Function
namespace CannasHarness.Delzant

/-- On a Lindelöf space, compatibility of the chart measures suffices for the
whole open cover, even if its index set is not countable. The resulting
measure agrees on every chart, not only on the selected countable subcover. -/
theorem ch30GlueMeasures_existsUnique_openCover {X ι : Type*}
    [TopologicalSpace X] [LindelofSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty ι]
    (U : ι → Set X) (μ : ι → Measure X) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ)
    (hcompat : ∀ i j, (μ i).restrict (U i ∩ U j) = (μ j).restrict (U i ∩ U j)) :
    ∃! ν : Measure X, ∀ j, ν.restrict (U j) = (μ j).restrict (U j) := by
  obtain ⟨t, ht, hc⟩ := isLindelof_univ.elim_countable_subcover U hU hcov.ge
  let i₀ := Classical.choice (inferInstance : Nonempty ι)
  let r := insert i₀ t
  letI : Countable r := ht.insert i₀
  letI : Nonempty r := ⟨⟨i₀, mem_insert _ _⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat r
  let g (i : ℕ) := (f i).1
  have hg : (⋃ i, U (g i)) = univ := by
    apply subset_antisymm (subset_univ _)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hc hx)
    obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
    obtain ⟨j, hj⟩ := hf ⟨i, mem_insert_of_mem _ hit⟩
    exact mem_iUnion.mpr ⟨j, by simpa only [g,hj] using hxi⟩
  let ν := ch30GlueMeasures (U ∘ g) (μ ∘ g)
  have hUg : ∀ i, MeasurableSet ((U ∘ g) i) := fun i => (hU (g i)).measurableSet
  have hselected (i : ℕ) : ν.restrict (U (g i)) = (μ (g i)).restrict (U (g i)) :=
    ch30GlueMeasures_restrict (U ∘ g) (μ ∘ g) hUg hg (fun i j => hcompat (g i) (g j)) i
  have hall (j : ι) : ν.restrict (U j) = (μ j).restrict (U j) := by
    apply ch30Measure_ext_of_restrict_cover (U ∘ g) hUg hg
    intro i
    change (ν.restrict (U j)).restrict (U (g i)) = ((μ j).restrict (U j)).restrict (U (g i))
    have hi : MeasurableSet (U (g i)) := (hU (g i)).measurableSet
    have hj : MeasurableSet (U j) := (hU j).measurableSet
    calc
      (ν.restrict (U j)).restrict (U (g i)) =
          (ν.restrict (U (g i))).restrict (U j) := by
        rw [Measure.restrict_restrict hi, Measure.restrict_restrict hj, inter_comm]
      _ = ((μ (g i)).restrict (U (g i))).restrict (U j) := by rw [hselected i]
      _ = ((μ j).restrict (U j)).restrict (U (g i)) := by
        rw [Measure.restrict_restrict hj, Measure.restrict_restrict hi,
          inter_comm (U (g i)) (U j)]
        exact (hcompat j (g i)).symm
  exact ⟨ν, hall, fun ν' hν' => ch30Measure_ext_of_restrict_cover (U ∘ g) hUg hg
    (fun i => (hν' (g i)).trans (hselected i).symm)⟩

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30GlueMeasures_existsUnique_openCover

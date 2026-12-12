import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Select countably many *actual opens of the same topology*.
Agreement of Borel restrictions is then an equality on the
entire covered open. There is no finite mass hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing

variable {Q : Type*} [TopologicalSpace Q] [SecondCountableTopology Q]

theorem exists_actual_enumerated_open_subcover {ι : Type*} (U : ι→Opens Q) (i₀ : ι) :
    ∃ f : ℕ→ι,(⋃ n,(U (f n):Set Q))=⋃ i,(U i:Set Q) := by
  obtain ⟨I,hI,hEq⟩ := isOpen_iUnion_countable (fun i=>(U i:Set Q)) (fun i=>(U i).isOpen)
  let f := enumerateCountable hI i₀
  refine ⟨f,subset_antisymm (iUnion_subset fun n=>subset_iUnion (fun i => (U i : Set Q)) (f n)) ?_⟩
  rw [←hEq]
  refine iUnion₂_subset fun i hi=>?_ 
  obtain ⟨n,hn⟩ := subset_range_enumerate hI i₀ hi
  rw [←hn]
  exact subset_iUnion (fun k => (U (f k):Set Q)) n

section Measure
variable [MeasurableSpace Q]

theorem exists_actual_countable_Borel_agreement_neighborhoods
    (R : Opens Q) (μ ν : Measure Q)
    (h : ∀ x∈R,∃ U : Opens Q,x∈U ∧ (U:Set Q)⊆R ∧ μ.restrict U=ν.restrict U) :
    ∃ U : ℕ→Opens Q,(⋃ i,(U i:Set Q))=(R:Set Q) ∧
      ∀ i,(U i:Set Q)⊆R ∧ μ.restrict (U i)=ν.restrict (U i) := by
  let I := {U : Opens Q | (U:Set Q)⊆R ∧ μ.restrict U=ν.restrict U}
  let i₀ : I := ⟨⊥,by
    change (∅:Set Q)⊆(R:Set Q) ∧ μ.restrict ∅=ν.restrict ∅
    simp⟩
  have hUnion : (⋃ i : I,(i.val:Set Q))=(R:Set Q) := by
    refine subset_antisymm (iUnion_subset (fun i=>i.property.1)) ?_
    intro x hx
    obtain ⟨O,hxO,hO,hM⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨O,hO,hM⟩,hxO⟩
  obtain ⟨f,hf⟩ := exists_actual_enumerated_open_subcover (fun i : I=>i.val) i₀
  exact ⟨fun i=>(f i).val,hf.trans hUnion,fun i=>(f i).property⟩

theorem actual_Borel_agreement_on_entire_open
    (R : Opens Q) (μ ν : Measure Q)
    (h : ∀ x∈R,∃ U : Opens Q,x∈U ∧ (U:Set Q)⊆R ∧ μ.restrict U=ν.restrict U) :
    μ.restrict R=ν.restrict R := by
  obtain ⟨U,hU,hW⟩ := exists_actual_countable_Borel_agreement_neighborhoods R μ ν h
  rw [←hU]
  exact Measure.restrict_iUnion_congr.mpr fun i=>(hW i).2

omit [SecondCountableTopology Q] in
theorem actual_measure_open_comap_eq_iff_restrict [BorelSpace Q]
    (R : Opens Q) (μ ν : Measure Q) :
    Measure.comap (Subtype.val : R→Q) μ=Measure.comap (Subtype.val : R→Q) ν ↔
      μ.restrict R=ν.restrict R := by
  let j : R→Q := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe R.isOpen.measurableSet
  have hr : range j=(R:Set Q) := Subtype.range_coe
  have hM (σ : Measure Q) : Measure.map j (Measure.comap j σ)=σ.restrict R := by rw [hj.map_comap,hr]
  refine ⟨fun h=>(hM μ).symm.trans ((congrArg (Measure.map j) h).trans (hM ν)),fun h=>?_⟩
  exact hj.map_injective ((hM μ).trans (h.trans (hM ν).symm))
end Measure

#print axioms exists_actual_enumerated_open_subcover
#print axioms exists_actual_countable_Borel_agreement_neighborhoods
#print axioms actual_Borel_agreement_on_entire_open
#print axioms actual_measure_open_comap_eq_iff_restrict
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing

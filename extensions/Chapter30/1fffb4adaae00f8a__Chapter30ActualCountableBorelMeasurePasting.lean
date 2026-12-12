import CannasHarness.Chapter30ActualCountableBorelRestrictionUnion
import Mathlib.Order.Disjointed

/-! Paste compatible countable-cover measures by actual disjoint
Borel owners. The result is unique with the stated support in the
covered open, equivalently a unique measure on that open subtype.
Neither local finiteness nor sigma finiteness is needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing

variable {Q ι : Type*} [TopologicalSpace Q] [SecondCountableTopology Q]
  [MeasurableSpace Q] [BorelSpace Q]

theorem actual_Borel_measure_pasting_on_open (U : ι→Opens Q) (σ : ι→Measure Q)
    (R : Opens Q) (hCover : (⋃ i,(U i:Set Q))=(R:Set Q))
    (hCompat : ∀ i j,(σ i).restrict ((U i:Set Q)∩(U j:Set Q)) =
      (σ j).restrict ((U i:Set Q)∩(U j:Set Q))) :
    ∃! ν : Measure Q,ν.restrict R=ν ∧ ∀ i,ν.restrict (U i)=(σ i).restrict (U i) := by
  classical
  by_cases hi : Nonempty ι
  · obtain ⟨f,hf'⟩ := exists_actual_enumerated_open_subcover U (Classical.choice hi)
    have hf : (⋃ n,(U (f n):Set Q))=(R:Set Q) := hf'.trans hCover
    let W (n : ℕ) : Set Q := U (f n)
    let B := disjointed W
    let m : Measure Q := Measure.sum fun n=>(σ (f n)).restrict (B n)
    have hW (i : ι) : (U i:Set Q)⊆(R:Set Q) := hCover ▸ subset_iUnion (fun j=>(U j:Set Q)) i
    have hU : (⋃ n,B n)=(R:Set Q) := (iUnion_disjointed (f:=W)).trans hf
    have hB_le (n : ℕ) : B n⊆(U (f n):Set Q) := disjointed_subset W n
    have hB (n : ℕ) : MeasurableSet (B n) :=
      MeasurableSet.disjointed (fun j=>(U (f j)).isOpen.measurableSet) n
    have hD := disjoint_disjointed W
    have hSupport : m.restrict R=m := by
      change (Measure.sum (fun n=>(σ (f n)).restrict (B n))).restrict (R:Set Q)=_
      rw [Measure.restrict_sum _ R.isOpen.measurableSet]
      congr 1
      funext n
      rw [Measure.restrict_restrict R.isOpen.measurableSet,
        inter_eq_self_of_subset_right ((hB_le n).trans (hW (f n)))]
    have hLocal (i : ι) : m.restrict (U i)=(σ i).restrict (U i) := by
      have hMem : MeasurableSet (U i:Set Q) := (U i).isOpen.measurableSet
      have hJ : (⋃ n,(U i:Set Q)∩B n)=(U i:Set Q) := by
        rw [←inter_iUnion,hU,inter_eq_self_of_subset_left (hW i)]
      have hDJ : Pairwise (Disjoint on (fun n=>(U i:Set Q)∩B n)) :=
        fun a b hab=>(hD hab).mono inter_subset_right inter_subset_right
      have hMJ (n : ℕ) : MeasurableSet ((U i:Set Q)∩B n) := hMem.inter (hB n)
      change (Measure.sum (fun n=>(σ (f n)).restrict (B n))).restrict (U i:Set Q)=_
      have hSum : (σ i).restrict (U i:Set Q)=Measure.sum (fun n=>(σ i).restrict ((U i:Set Q)∩B n)) :=
        (congrArg (σ i).restrict hJ).symm.trans (Measure.restrict_iUnion hDJ hMJ)
      rw [Measure.restrict_sum _ hMem,hSum]
      congr 1
      funext n
      rw [Measure.restrict_restrict hMem]
      have hSub : (U i:Set Q)∩B n⊆(U (f n):Set Q)∩(U i:Set Q) :=
        fun _ hz=>⟨hB_le n hz.2,hz.1⟩
      exact Measure.restrict_congr_mono hSub (hCompat (f n) i)
    refine ⟨m,⟨hSupport,hLocal⟩,fun ν hν=>?_⟩
    have hE : ν.restrict R=m.restrict R := by
      rw [←hf]
      exact Measure.restrict_iUnion_congr.mpr fun n=>(hν.2 (f n)).trans (hLocal (f n)).symm
    exact hν.1.symm.trans (hE.trans hSupport)
  · letI : IsEmpty ι := not_nonempty_iff.mp hi
    have hR : (R:Set Q)=∅ := by rw [←hCover]; simp
    refine ⟨0,⟨by simp,fun i=>isEmptyElim i⟩,fun ν hν=>?_⟩
    simpa [hR] using hν.1.symm

theorem actual_Borel_measure_pasting_on_literal_open_subtype (U : ι→Opens Q) (σ : ι→Measure Q)
    (R : Opens Q) (hCover : (⋃ i,(U i:Set Q))=(R:Set Q))
    (hCompat : ∀ i j,(σ i).restrict ((U i:Set Q)∩(U j:Set Q)) =
      (σ j).restrict ((U i:Set Q)∩(U j:Set Q)))
    (hSupport : ∀ i,(σ i).restrict (U i)=σ i) :
    ∃! ν : Measure R,∀ i,(Measure.map (Subtype.val : R→Q) ν).restrict (U i)=σ i := by
  let j : R→Q := Subtype.val
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe R.isOpen.measurableSet
  have hRan : range j=(R:Set Q) := Subtype.range_coe
  obtain ⟨μ,⟨hR,hLocal⟩,hU⟩ := actual_Borel_measure_pasting_on_open U σ R hCover hCompat
  let ν := Measure.comap j μ
  have hMap : Measure.map j ν=μ := by rw [hj.map_comap,hRan,hR]
  refine ⟨ν,fun i=>?_,fun η hη=>?_⟩
  · rw [hMap,hLocal i,hSupport i]
  · have hAll : (Measure.map j η).restrict (R:Set Q)=Measure.map j η := by
      rw [hj.restrict_map]
      have hr : j ⁻¹' (R:Set Q)=univ := by ext z; simp [j]
      rw [hr,Measure.restrict_univ]
    apply hj.map_injective
    rw [hMap]
    exact hU (Measure.map j η) ⟨hAll,fun i=>(hη i).trans (hSupport i).symm⟩

#print axioms actual_Borel_measure_pasting_on_open
#print axioms actual_Borel_measure_pasting_on_literal_open_subtype
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing

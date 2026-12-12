import CannasHarness.Chapter30ActualCoverCountableLiftMeasure
import CannasHarness.Chapter30ActualEvenCoverSheets
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! First construct the measure of a genuine covering by local
injective Borel lifts. Only THEN prove its covering degree.
An independently normalized finite multiplier is not an input
to the source measure construction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville
open Ch30FiniteCoverVolume

variable {P N : Type*} [TopologicalSpace P] [TopologicalSpace N]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace N] [BorelSpace N]

/-- The Borel measure is obtained from arbitrary open sheets of a
local homeomorphism, without even a degree or a symplectic input. -/
theorem exists_actual_local_homeomorph_borel_measure_lift [LindelofSpace P]
    (q : P→N) (ν : Measure N) (hq : IsLocalHomeomorph q) :
    ∃ η : Measure P, ∀ (S : Set P), MeasurableSet S → InjOn q S → η S=ν (q '' S) := by
  classical
  by_cases hP : Nonempty P
  · have hLocal (x : P) :
        ∃ U : Set P, IsOpen U ∧ x∈U ∧ MeasurableEmbedding (q ∘ (Subtype.val : U→P)) := by
      obtain ⟨c,hx,he⟩ := hq x
      refine ⟨c.source,c.open_source,hx,?_⟩
      rw [he]
      exact c.isOpenEmbedding_restrict.measurableEmbedding
    choose U hU hx hEmb using hLocal
    have hCov : (univ : Set P)⊆⋃ x,U x := fun x _=>mem_iUnion.mpr ⟨x,hx x⟩
    obtain ⟨T,hCount,hCover⟩ := isLindelof_univ.elim_countable_subcover U hU hCov
    obtain ⟨p⟩ := hP
    obtain ⟨t,ht,_⟩ := mem_iUnion₂.mp (hCover (mem_univ p))
    obtain ⟨u,hu⟩ := hCount.exists_eq_range ⟨t,ht⟩
    let V : ℕ→Set P := U ∘ u
    have hV : (⋃ i,V i)=univ := by
      rw [hu,biUnion_range] at hCover
      exact univ_subset_iff.mp hCover
    let η := actualCountableCoverLiftMeasure q ν V
    exact ⟨η,fun S hS hInj=>actual_countable_cover_lift_exact_on_measurable_injective_set
      q ν V (fun i=>(hU (u i)).measurableSet) hV (fun i=>hEmb (u i)) hS hInj⟩
  · letI : IsEmpty P := not_nonempty_iff.mp hP
    exact ⟨0,fun S _ _ => by rw [eq_empty_of_isEmpty S,image_empty,measure_empty,measure_empty]⟩

/-- A finite sheet calculation for the already constructed lift
measure (or any measure satisfying its exact local criterion).
The number of sheets is the cardinality of the actual fiber. -/
theorem actual_cover_lift_pushforward_eq_degree [LindelofSpace N]
    (q : P→N) (ν : Measure N) (η : Measure P) (hQ : Continuous q)
    (hCover : IsCoveringMap q) (d : ℕ)
    (hCard : ∀ x : N,Nonempty ((q ⁻¹' {x}) ≃ Fin d))
    (hLift : ∀ (S : Set P), MeasurableSet S → InjOn q S → η S=ν (q '' S)) :
    Measure.map q η=(d:ℝ≥0∞) • ν := by
  classical
  have hNear (x : N) : ∃ U : Set N,IsOpen U ∧ x∈U ∧
      ∀ S : Set N, MeasurableSet S → S⊆U → (Measure.map q η) S=((d:ℝ≥0∞) • ν) S := by
    obtain ⟨e⟩ := hCard x
    let J := q ⁻¹' {x}
    letI : Fintype J := Fintype.ofEquiv (Fin d) e.symm
    have hCardJ : Fintype.card J=d := (Fintype.card_congr e).trans (Fintype.card_fin d)
    obtain ⟨hi,U,hx,hU,_,b,hb⟩ := hCover x
    letI : DiscreteTopology J := hi
    refine ⟨U,hU,hx,?_⟩
    intro S hS hSU
    let T (i : J) := range (actualEvenCoverBranch b i) ∩ q ⁻¹' S
    have hT (i : J) : MeasurableSet (T i) :=
      (isOpen_actualEvenCoverBranch_range b (hU.preimage hQ) i).measurableSet.inter
        (hQ.measurable hS)
    have hIn (i : J) : InjOn q (T i) :=
      (injOn_actualEvenCoverBranch_range b hb i).mono inter_subset_left
    have hImage (i : J) : q '' T i=S := by
      ext y
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact hp.2
      · intro h
        let z : U := ⟨y,hSU h⟩
        have hp := actualEvenCoverBranch_apply_projection b hb i z
        refine ⟨actualEvenCoverBranch b i z,⟨mem_range_self z,?_⟩,hp⟩
        change q (actualEvenCoverBranch b i z)∈S
        rwa [hp]
    have hMass (i : J) : η (T i)=ν S := (hLift _ (hT i) (hIn i)).trans (congrArg ν (hImage i))
    have hPair : Pairwise (Disjoint on T) := fun i j h=>
      ((actualEvenCoverBranch_ranges_disjoint b) h).mono inter_subset_left inter_subset_left
    have hUnion : (⋃ i,T i)=q ⁻¹' S := by
      change (⋃ i,range (actualEvenCoverBranch b i) ∩ q ⁻¹' S)=_
      rw [←iUnion_inter,actualEvenCoverBranch_ranges_cover b]
      exact inter_eq_right.mpr (preimage_mono hSU)
    rw [Measure.map_apply hQ.measurable hS,←hUnion,measure_iUnion hPair hT,Measure.smul_apply]
    simp only [hMass,tsum_fintype,Finset.sum_const,Finset.card_univ,hCardJ,nsmul_eq_mul,smul_eq_mul]
  choose U hU hx hE using hNear
  have hCov : (univ : Set N)⊆⋃ x,U x := fun x _=>mem_iUnion.mpr ⟨x,hx x⟩
  obtain ⟨T,hCount,hT⟩ := isLindelof_univ.elim_countable_subcover U hU hCov
  apply Measure.ext_of_biUnion_eq_univ hCount (univ_subset_iff.mp hT)
  intro t _
  ext S hS
  rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
  exact hE t _ (hS.inter (hU t).measurableSet) inter_subset_right

#print axioms exists_actual_local_homeomorph_borel_measure_lift
#print axioms actual_cover_lift_pushforward_eq_degree
end CannasHarness.Smooth.Ch30ActualCoverLiouville

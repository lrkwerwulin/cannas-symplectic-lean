import CannasHarness.Chapter30ActualSymplecticSheetLiouville
import CannasHarness.Chapter30ActualEvenCoverSheets
import Mathlib.Topology.Compactness.Lindelof

/-! On a true finite symplectic covering the full Liouville measure
pushes down with the literal number of sheets. Both measures are the
actual Def.30.1 measures in the original native charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open Function Set MeasureTheory Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30FiniteCoverVolume

variable {n : ℕ} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace N] [ChartedSpace (RealCoordinates (2*n)) N]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ N] [MeasurableSpace N] [BorelSpace N]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

/-- Simultaneously shrink an evenly covered neighborhood into
paired original manifold charts for all of the actual finite sheets.
A Borel test there receives exactly one unchanged mass per sheet. -/
theorem actual_evenly_covered_liouville_cardinality_neighborhood
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (f : M→N) (hf : ContMDiff IE IE ∞ f) (hP : Form.pullback f v.form=w.form)
    {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    (q : N) (U : Set N) (hq : q∈U) (hU : IsOpen U)
    (H : f ⁻¹' U ≃ₜ U×I) (hH : ∀ x : f ⁻¹' U,(H x).1.val=f x) :
    ∃ V : Set N, IsOpen V ∧ q∈V ∧
      ∀ A : Set N, MeasurableSet A → A⊆V →
        (Measure.map f η.measure) A=((Fintype.card I:ℝ≥0∞) • ν.measure) A := by
  classical
  let b (i : I) := actualEvenCoverBranch H i
  let K (i : I) : Set M := range (b i)
  let p (i : I) : M := b i ⟨q,hq⟩
  let R : Set U := ⋂ i : I, b i ⁻¹' (chartAt ES (p i)).source
  have hR : IsOpen R := isOpen_iInter_of_finite fun i =>
    (chartAt ES (p i)).open_source.preimage (continuous_actualEvenCoverBranch H i)
  let V : Set N := ((Subtype.val : U→N) '' R) ∩ (chartAt ES q).source
  have hV : IsOpen V :=
    (hU.isOpenMap_subtype_val _ hR).inter (chartAt ES q).open_source
  have hqR : (⟨q,hq⟩ : U)∈R := mem_iInter.mpr fun i => mem_chart_source ES (p i)
  have hVq : q∈V := ⟨⟨⟨q,hq⟩,hqR,rfl⟩,mem_chart_source ES q⟩
  have hVU : V⊆U := by
    rintro _ ⟨⟨u,_,rfl⟩,_⟩
    exact u.2
  have proj (i : I) (u : U) : f (b i u)=u.val := actualEvenCoverBranch_apply_projection H hH i u
  refine ⟨V,hV,hVq,?_⟩
  intro A hA hAV
  let S (i : I) := K i ∩ f ⁻¹' A
  have hSo (i : I) : IsOpen (K i) :=
    isOpen_actualEvenCoverBranch_range H (hU.preimage hf.continuous) i
  have hSm (i : I) : MeasurableSet (S i) :=
    (hSo i).measurableSet.inter (hf.continuous.measurable hA)
  have hSource (i : I) : S i⊆(chartAt ES (p i)).source := by
    rintro _ ⟨⟨u,rfl⟩,hu⟩
    have huA : u.val∈A := proj i u ▸ hu
    obtain ⟨t,ht,he⟩ := (hAV huA).1
    have huR : u∈R := (Subtype.ext he : t=u) ▸ ht
    exact mem_iInter.mp huR i
  have hTarget (i : I) : MapsTo f (S i) (chartAt ES q).source :=
    fun _ hx => (hAV hx.2).2
  have hInj (i : I) : InjOn f (S i) :=
    (injOn_actualEvenCoverBranch_range H hH i).mono inter_subset_left
  have hImage (i : I) : f '' S i=A := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.2
    · intro ht
      let u : U := ⟨t,hVU (hAV ht)⟩
      refine ⟨b i u,⟨mem_range_self u,?_⟩,proj i u⟩
      change f (b i u)∈A
      rwa [proj i u]
  have hMass (i : I) : η.measure (S i)=ν.measure A := by
    have h := actual_smooth_symplectic_liouville_image_on_injective_chart_pair
      w v η ν f hf hP (p i) q (S i) (hSm i) (hSource i) (hTarget i) (hInj i)
    rwa [hImage i,eq_comm] at h
  have hUnion : (⋃ i,S i)=f ⁻¹' A := by
    change (⋃ i,K i ∩ f ⁻¹' A)=f ⁻¹' A
    rw [←iUnion_inter,(actualEvenCoverBranch_ranges_cover H : (⋃ i,K i)=f ⁻¹' U)]
    exact inter_eq_right.mpr (preimage_mono (hAV.trans hVU))
  have hDisj : Pairwise (Disjoint on S) := fun i j hij =>
    ((actualEvenCoverBranch_ranges_disjoint H) hij).mono inter_subset_left inter_subset_left
  rw [Measure.map_apply hf.continuous.measurable hA,←hUnion,measure_iUnion hDisj hSm,
    Measure.smul_apply]
  simp only [hMass,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,smul_eq_mul]

/-- Degree counted by a true finite fiber equivalence; the entire
pushforward equals degree times Liouville, including every Borel
set and potentially infinite total mass. -/
theorem actual_finite_symplectic_cover_liouville_map_eq [LindelofSpace N]
    (w : SymplecticForm ES M) (v : SymplecticForm ES N)
    (η : LiouvilleMeasure w) (ν : LiouvilleMeasure v)
    (f : M→N) (hf : ContMDiff IE IE ∞ f) (hP : Form.pullback f v.form=w.form)
    (hCover : IsCoveringMap f) (k : ℕ)
    (hCard : ∀ q : N,Nonempty ((f ⁻¹' {q}) ≃ Fin k)) :
    Measure.map f η.measure=(k:ℝ≥0∞) • ν.measure := by
  classical
  have hNear (q : N) : ∃ V : Set N, IsOpen V ∧ q∈V ∧
      ∀ A : Set N, MeasurableSet A → A⊆V →
        (Measure.map f η.measure) A=((k:ℝ≥0∞) • ν.measure) A := by
    obtain ⟨e⟩ := hCard q
    letI : Fintype (f ⁻¹' {q}) := Fintype.ofEquiv (Fin k) e.symm
    have hk : Fintype.card (f ⁻¹' {q})=k := (Fintype.card_congr e).trans (Fintype.card_fin k)
    obtain ⟨hDisc,U,hq,hU,_,H,hH⟩ := hCover q
    letI : DiscreteTopology (f ⁻¹' {q}) := hDisc
    obtain ⟨V,hV,hqV,hEq⟩ := actual_evenly_covered_liouville_cardinality_neighborhood
      w v η ν f hf hP q U hq hU H hH
    exact ⟨V,hV,hqV,fun A hA hAV => hk ▸ hEq A hA hAV⟩
  choose V hVo hVq hE using hNear
  have hCoverV : (univ : Set N)⊆⋃ q,V q := fun q _ => mem_iUnion.mpr ⟨q,hVq q⟩
  obtain ⟨C,hCount,hC⟩ := isLindelof_univ.elim_countable_subcover V hVo hCoverV
  apply Measure.ext_of_biUnion_eq_univ hCount (eq_univ_of_univ_subset hC)
  intro q _
  ext A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
  exact hE q _ (hA.inter (hVo q).measurableSet) inter_subset_right

#print axioms actual_evenly_covered_liouville_cardinality_neighborhood
#print axioms actual_finite_symplectic_cover_liouville_map_eq
end CannasHarness.Smooth.Ch30FiniteCoverVolume

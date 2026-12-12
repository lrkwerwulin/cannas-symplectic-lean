import CannasHarness.Chapter30ActualBookRegularSaturatedClockLaw
import CannasHarness.Chapter30ActualRegularSaturatedBandCover

/-! The actual countable original regular-band cover gives
disjoint saturated Borel ownership. Summing the original
finite-cover laws yields precisely the Borel pushforward on
the entire regular band. Each term is a normalized true
slice-level mass; a global reduced-volume identification is
a separate comparison, not used in this proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualPhaseHaar CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M] [MeasurableSpace M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))

structure ActualBookRegularSaturatedBandOwners
    (ψ : SmoothAction D G ES M) (μ : M→TD) (J : Set TD) where
  center : ℕ→M
  centers_in_band : ∀ i, μ (center i)∈J
  packet : ∀ i,ActualBookRegularSaturatedFootprint ψ μ (center i)
  piece : ℕ→Set M
  piece_selection : piece=disjointed (fun i=>((packet i).openFootprint:Set M)∩μ ⁻¹' J)
  piece_measurable : ∀ i,MeasurableSet (piece i)
  piece_subset : ∀ i,piece i⊆(packet i).openFootprint
  piece_band : ∀ i,piece i⊆μ ⁻¹' J
  piece_saturated : ∀ i,actualCoareaSaturatedOriginalSet (ψ:=ψ) (piece i)
  disjoint_pieces : Pairwise (Disjoint on piece)
  whole_band : (⋃ i,piece i)=μ ⁻¹' J

variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel I→L[ℝ]ℝ)}
  {J : Set (CircleProductModel I→L[ℝ]ℝ)}
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]
  [BorelSpace M] (hμ : IsMomentMap ψ w μ)

include hμ in
theorem exists_actual_book_regular_saturated_band_owners
    (C : ActualBookRegularSaturatedBandCover ψ μ J) (hJ : MeasurableSet J)
    (hT : (μ ⁻¹' J).Nonempty) : Nonempty (ActualBookRegularSaturatedBandOwners ψ μ J) := by
  classical
  let T := μ ⁻¹' J
  obtain ⟨x,hx⟩ := hT
  have hxC : x∈⋃ p : C.centers,((C.packet p).openFootprint:Set M)∩T := by rw [C.covers]; exact hx
  obtain ⟨p,_⟩ := mem_iUnion.mp hxC
  obtain ⟨e,hr⟩ := C.countable_centers.exists_eq_range ⟨p.val,p.property⟩
  let k (i : ℕ) : C.centers := ⟨e i,by rw [hr]; exact mem_range_self i⟩
  have hκ (q : C.centers) : ∃ i,k i=q := by
    have h : q.val∈range e := hr ▸ q.property
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Subtype.ext hi⟩
  let U (i : ℕ) : Set M := ((C.packet (k i)).openFootprint:Set M)∩T
  have hU : ⋃ i,U i = T := by
    change (⋃ i,U i)=μ ⁻¹' J
    rw [←C.covers]
    ext y
    constructor
    · rintro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨k i,hi⟩
    · rintro hy
      obtain ⟨q,hq⟩ := mem_iUnion.mp hy
      obtain ⟨i,rfl⟩ := hκ q
      exact mem_iUnion.mpr ⟨i,hq⟩
  have hMeas (i : ℕ) : MeasurableSet (U i) :=
    (C.packet (k i)).openFootprint.isOpen.measurableSet.inter (hμ.smooth.continuous.measurable hJ)
  have hSat (i : ℕ) : actualCoareaSaturatedOriginalSet (ψ:=ψ) (U i) :=
    C.piece_saturated hμ (k i)
  exact ⟨⟨fun i=>(k i).val.val,fun i=>(k i).val.property,
    fun i=>C.packet (k i),disjointed U,rfl,MeasurableSet.disjointed hMeas,
    fun i=>(disjointed_subset U i).trans inter_subset_left,
    fun i=>(disjointed_subset U i).trans inter_subset_right,
    actual_coarea_saturated_disjointed U hSat,disjoint_disjointed U,iUnion_disjointed.trans hU⟩⟩

def ActualBookRegularSaturatedBandOwners.clockDensity
    (O : ActualBookRegularSaturatedBandOwners ψ μ J) (c : TD) : ℝ≥0∞ :=
  ∑' i,(O.packet i).normalizedClock hμ (O.piece i) c

variable [DecidableEq I] [SecondCountableTopology M]

theorem ActualBookRegularSaturatedBandOwners.clockDensity_measure
    (O : ActualBookRegularSaturatedBandOwners ψ μ J)
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) :
    Measurable (O.clockDensity hμ) ∧
    Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity (O.clockDensity hμ) := by
  let ρ (i : ℕ) := (O.packet i).normalizedClock hμ (O.piece i)
  let q := (actualCoareaContinuousDualBasis bᵖ).addHaar
  have hLaw (i : ℕ) := (O.packet i).normalizedClock_measure hμ η hω (O.piece i)
    (O.piece_measurable i) (O.piece_subset i) (O.piece_saturated i)
  have hρ (i : ℕ) : Measurable (ρ i) := (hLaw i).1
  refine ⟨Measurable.tsum hρ,?_⟩
  ext V hV
  have hm := hμ.smooth.continuous.measurable
  have hmV := hm hV
  have hDis : Pairwise (Disjoint on fun i=>μ ⁻¹' V∩O.piece i) :=
    O.disjoint_pieces.mono fun _ _ he=>he.mono inter_subset_right inter_subset_right
  have hPiece (i : ℕ) : MeasurableSet (μ ⁻¹' V∩O.piece i) :=
    hmV.inter (O.piece_measurable i)
  rw [Measure.map_apply hm hV,Measure.restrict_apply hmV,←O.whole_band,inter_iUnion,
    measure_iUnion hDis hPiece,withDensity_apply _ hV]
  change (∑' i,η.measure (μ ⁻¹' V∩O.piece i))=∫⁻ c in V,(∑' i,ρ i c) ∂q
  rw [lintegral_tsum (fun i=>(hρ i).aemeasurable)]
  apply tsum_congr
  intro i
  rw [←Measure.restrict_apply hmV,←Measure.map_apply hm hV,(hLaw i).2,withDensity_apply _ hV]

variable [T2Space M]

/-- On any Borel collection of actual regular values, obtain
the exact Borel pushforward of the entire original preimage.
An empty preimage gives zero; otherwise the density is the
sum of the independently identified, correctly normalized
slice masses on disjoint literal original ownership pieces. -/
theorem actual_original_regular_band_saturated_clock_decomposition
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (hJ : MeasurableSet J)
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ) :
    (μ ⁻¹' J=∅ ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J))=0) ∨
    ∃ O : ActualBookRegularSaturatedBandOwners ψ μ J,
      Measurable (O.clockDensity hμ) ∧ Measure.map μ (η.measure.restrict (μ ⁻¹' J)) =
        (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity (O.clockDensity hμ) := by
  by_cases hT : (μ ⁻¹' J).Nonempty
  · letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
    obtain ⟨C⟩ := exists_actual_book_regular_saturated_band_cover hμ hᵐ hReg
    obtain ⟨O⟩ := exists_actual_book_regular_saturated_band_owners hμ C hJ hT
    exact Or.inr ⟨O,O.clockDensity_measure hμ η hω⟩
  · have hE := Set.not_nonempty_iff_eq_empty.mp hT
    exact Or.inl ⟨hE,by rw [hE,Measure.restrict_empty,Measure.map_zero]⟩

#print axioms exists_actual_book_regular_saturated_band_owners
#print axioms ActualBookRegularSaturatedBandOwners.clockDensity
#print axioms ActualBookRegularSaturatedBandOwners.clockDensity_measure
#print axioms actual_original_regular_band_saturated_clock_decomposition
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

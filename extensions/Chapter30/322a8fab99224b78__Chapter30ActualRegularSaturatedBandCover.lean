import CannasHarness.Chapter30ActualBookRegularSaturatedFootprint

/-! For the original momentum map, actually cover the entire
preimage of a set of regular values. The cover consists of
literal saturated finite-degree native footprints intersected
with that band. Countability is derived from the original
source topology, not from a supplied chart cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000
noncomputable section
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualFreePhaseReduction

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.topSlice
  ActualBookRegularSaturatedFootprint.chartSlice ActualBookRegularSaturatedFootprint.actionH

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ID" => 𝓘(ℝ,D)

structure ActualBookRegularSaturatedBandCover (ψ : SmoothAction D G ES M)
    (μ : M→TD) (J : Set TD) where
  centers : Set (μ ⁻¹' J)
  countable_centers : centers.Countable
  packet : ∀ p : centers,ActualBookRegularSaturatedFootprint ψ μ p.val.val
  covers : (⋃ p : centers,((packet p).openFootprint:Set M)∩μ ⁻¹' J)=μ ⁻¹' J

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {μ : M→(D→L[ℝ]ℝ)}
  {J : Set (D→L[ℝ]ℝ)}

theorem ActualBookRegularSaturatedBandCover.mem_piece
    (C : ActualBookRegularSaturatedBandCover ψ μ J) (p : C.centers) :
    p.val.val∈((C.packet p).openFootprint:Set M)∩μ ⁻¹' J :=
  ⟨(C.packet p).center_mem,p.val.property⟩

/-- Disjointing actual chosen Borel opens keeps the literal
G-saturation, by invariance also under the inverse action. -/
theorem actual_coarea_saturated_disjointed (U : ℕ→Set M)
    (hI : ∀ i,actualCoareaSaturatedOriginalSet (ψ:=ψ) (U i)) (i : ℕ) :
    actualCoareaSaturatedOriginalSet (ψ:=ψ) (disjointed U i) := by
  intro g p hp
  rw [disjointed_eq_inter_compl] at hp ⊢
  refine ⟨hI i g p hp.1,?_⟩
  apply mem_iInter₂.mpr
  intro j hj hG
  have hP := (actual_coarea_original_saturation_action_mem_iff (U j) (hI j) g p).mp hG
  exact mem_iInter₂.mp hp.2 j hj hP

variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
  {w : SymplecticForm (RealCoordinates (2*n)) M} (hμ : IsMomentMap ψ w μ)

include hμ in
theorem ActualBookRegularSaturatedBandCover.piece_isOpen
    (C : ActualBookRegularSaturatedBandCover ψ μ J) (p : C.centers) (hJ : IsOpen J) :
    IsOpen (((C.packet p).openFootprint:Set M)∩μ ⁻¹' J) :=
  (C.packet p).openFootprint.isOpen.inter (hJ.preimage hμ.smooth.continuous)

include hμ in
theorem actual_coarea_saturated_moment_preimage (J : Set TD) :
    actualCoareaSaturatedOriginalSet (ψ:=ψ) (μ ⁻¹' J) := by
  intro g x hx
  change μ (ψ.action g x)∈J
  rw [actual_original_phase_moment_action_invariant ψ w μ hμ]
  exact hx

include hμ in
theorem ActualBookRegularSaturatedBandCover.piece_saturated
    (C : ActualBookRegularSaturatedBandCover ψ μ J) (p : C.centers) :
    actualCoareaSaturatedOriginalSet (ψ:=ψ) (((C.packet p).openFootprint:Set M)∩μ ⁻¹' J) :=
  fun g x hx=>⟨(C.packet p).data.saturated g x hx.1,
    actual_coarea_saturated_moment_preimage hμ J g x hx.2⟩

variable [FiniteDimensional ℝ D] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [T2Space M]

include hμ in
theorem actual_book_original_regular_point_set_isOpen
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    IsOpen (actualBookOriginalRegularPointSet (n:=n) μ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨P⟩ := exists_actual_book_regular_saturated_footprint hμ p hp hmul
  exact Filter.mem_of_superset (P.openFootprint.isOpen.mem_nhds P.center_mem) P.regular

variable [SecondCountableTopology M]

include hμ in
theorem exists_actual_book_regular_saturated_band_cover
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (hReg : μ ⁻¹' J ⊆ actualBookOriginalRegularPointSet (n:=n) μ) :
    Nonempty (ActualBookRegularSaturatedBandCover ψ μ J) := by
  let T := μ ⁻¹' J
  let P (p : T) : ActualBookRegularSaturatedFootprint ψ μ p.val :=
    Classical.choice (exists_actual_book_regular_saturated_footprint hμ p.val (hReg p.property) hmul)
  let U (p : T) : Set M := (P p).openFootprint
  have hAll : T⊆⋃ p : T,U p :=
    fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,(P ⟨x,hx⟩).center_mem⟩
  obtain ⟨C,hC,hCT⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_countable_subcover U
    (fun p=>(P p).openFootprint.isOpen) hAll
  refine ⟨⟨C,hC,fun p=>P p.val,?_⟩⟩
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact hp.2
  · intro hx
    obtain ⟨p,hp,hU⟩ := mem_iUnion₂.mp (hCT hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hU,hx⟩

#print axioms ActualBookRegularSaturatedBandCover.mem_piece
#print axioms ActualBookRegularSaturatedBandCover.piece_isOpen
#print axioms actual_coarea_saturated_moment_preimage
#print axioms ActualBookRegularSaturatedBandCover.piece_saturated
#print axioms actual_book_original_regular_point_set_isOpen
#print axioms exists_actual_book_regular_saturated_band_cover
#print axioms actual_coarea_saturated_disjointed
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

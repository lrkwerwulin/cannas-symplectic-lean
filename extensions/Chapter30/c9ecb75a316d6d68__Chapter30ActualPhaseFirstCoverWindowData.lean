import CannasHarness.Chapter30ActualPhaseFirstUpstairsSheet

/-! An actual small open upstairs phase/slice coordinate sheet,
with its original injection and its true clock and Euclidean
frame. Existence is derived at every upstairs point. The Borel
preimage operator is restricted to its actual coordinate
domain and transport recovers the literal upstairs set. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD
local notation "IQ" => 𝓘(ℝ,TD×KS)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (μ : M→(D→L[ℝ]ℝ)) (I J : Type*)

structure ActualCoareaPhaseWindowData where
  phase : PartialDiffeomorph ID ID D G ∞
  split : PartialDiffeomorph IB IQ X (TD×KS) ∞
  first : ∀ x∈split.source,(split x).1=W.moment μ x
  domain : Opens (D×(TD×KS))
  domain_nested : (domain:Set (D×(TD×KS)))⊆actualCoareaProductDomain phase split
  original_inj : InjOn (actualCoareaProductParam W phase split) domain
  stockCenter : M
  stock_nested : (domain:Set (D×(TD×KS)))⊆(actualCoareaProductParam W phase split) ⁻¹'
    (chartAt ES stockCenter).source
  order : Fin (2*n) ≃ ActualCoareaSlot I J

namespace ActualCoareaPhaseWindowData
variable {W μ I J} (Q : ActualCoareaPhaseWindowData W μ I J)

/-- It is the actual image in the original topology of the
covering source, not an assumed regular Borel patch. -/
def sourceOpen : Opens (G×X) :=
  ⟨actualCoareaSourceParam Q.phase Q.split '' (Q.domain:Set (D×(TD×KS))),
    (actualCoareaSourceParam Q.phase Q.split).isOpen_image_of_subset_source
      Q.domain.isOpen Q.domain_nested⟩

def parameterSubset (T : Set (G×X)) : Set (D×(TD×KS)) :=
  (Q.domain:Set (D×(TD×KS))) ∩ (actualCoareaSourceParam Q.phase Q.split) ⁻¹' T

theorem parameter_subset_domain (T : Set (G×X)) : Q.parameterSubset T⊆Q.domain :=
  inter_subset_left

theorem parameter_subset_image_eq (T : Set (G×X)) (hT : T⊆Q.sourceOpen) :
    actualCoareaSourceParam Q.phase Q.split '' Q.parameterSubset T = T := by
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact hv.2
  · intro hx
    obtain ⟨v,hv,rfl⟩ := hT hx
    exact ⟨v,⟨hv,hx⟩,rfl⟩

variable [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]
  [MeasurableSpace (G×X)] [BorelSpace (G×X)]

theorem parameter_subset_measurable (T : Set (G×X)) (hT : MeasurableSet T) :
    MeasurableSet (Q.parameterSubset T) := by
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  let e := actualCoareaSourceParam Q.phase Q.split
  have hM := actual_coarea_partial_homeomorph_restricted_borel_preimage e T hT
  have he : (Q.domain:Set (D×(TD×KS))) ∩ e.source = Q.domain :=
    inter_eq_left.mpr Q.domain_nested
  have hp : (Q.domain:Set (D×(TD×KS))) ∩ (e.source ∩ e ⁻¹' T)=Q.parameterSubset T := by
    rw [←inter_assoc, he]
    rfl
  exact hp ▸ Q.domain.isOpen.measurableSet.inter hM
end ActualCoareaPhaseWindowData

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ B]
  [IsManifold 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,B) ∞ X]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  [Fintype I] [DecidableEq I] [Fintype J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

include hμ hmul b d in
theorem exists_actual_coarea_phase_window_at_upstairs_point (x : G×X) :
    ∃ Q : ActualCoareaPhaseWindowData W μ I J, x∈Q.sourceOpen := by
  obtain ⟨a,ha,hFirst⟩ := exists_actual_coarea_slice_split_chart W μ hμ hmul x.2
  let c := chartAt D x.1
  let P := (actualCoverTargetChart (E:=D) x.1).symm
  let v := (c x.1,a x.2)
  have hx₁ : x.1∈c.source := mem_chart_source D x.1
  have hv : v∈actualCoareaProductDomain P a := ⟨c.map_source hx₁,a.map_source ha⟩
  obtain ⟨O,hO,hDom,hIn,hStock⟩ := exists_actual_coarea_injective_parameter_piece W P a v hv
  obtain ⟨k⟩ := exists_actual_coarea_euclidean_frame_order W P a b d v hv
  let Q : ActualCoareaPhaseWindowData W μ I J :=
    ⟨P,a,hFirst,O,hDom,hIn,actualCoareaProductParam W P a v,hStock,k⟩
  refine ⟨Q,⟨v,hO,?_⟩⟩
  exact Prod.ext (c.left_inv hx₁) (a.left_inv ha)

#print axioms ActualCoareaPhaseWindowData.parameter_subset_image_eq
#print axioms ActualCoareaPhaseWindowData.parameter_subset_measurable
#print axioms exists_actual_coarea_phase_window_at_upstairs_point
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

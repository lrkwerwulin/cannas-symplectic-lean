import CannasHarness.Chapter30ActualOriginalCoarseBetaWindowFamily
import CannasHarness.Chapter30ActualCountableBorelMeasurePasting

/-! A countable subcover of an actual family of original
window-open images suffices. Paste only on the covered original
open, and prove uniqueness even if two different actual window
families cover it. No automatic whole-level coverage or reduced
volume theorem is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing
open Ch30ActualCrossWindow

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {η : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(D→L[ℝ]ℝ)} {hμ : IsMomentMap ψ η μ}
  {hmul : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2)}
  {c : D→L[ℝ]ℝ} {ι κ : Type*}
local notation "QO" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "Packet" => ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c

def actualOriginalCoarseBetaFamilyOpen (P : ι→Packet) : Opens QO :=
  ⟨⋃ i,(P i).openImage,isOpen_iUnion fun i=>(P i).openImage.isOpen⟩

theorem actual_original_coarse_beta_family_countable_subcover [SecondCountableTopology M]
    (P : ι→Packet) :
    ∃ I : Set ι,I.Countable ∧
      (⋃ i∈I,((P i).openImage:Set QO))=(actualOriginalCoarseBetaFamilyOpen P:Set QO) := by
  letI : SecondCountableTopology QO := actual_original_literal_orbit_second_countable μ hμ c
  exact isOpen_iUnion_countable (fun i=>((P i).openImage:Set QO)) (fun i=>(P i).openImage.isOpen)

theorem existsUnique_actual_original_beta_measure_on_covered_open [SecondCountableTopology M]
    (hω : ψ.IsSymplectic η) (P : ι→Packet) (R : Opens QO)
    (hCover : (actualOriginalCoarseBetaFamilyOpen P:Set QO)=(R:Set QO)) :
    letI := borel QO
    ∃! ν : Measure R,∀ i,(Measure.map (Subtype.val : R→QO) ν).restrict (P i).openImage=
      (P i).betaMeasure hω := by
  letI : SecondCountableTopology QO := actual_original_literal_orbit_second_countable μ hμ c
  letI : MeasurableSpace QO := borel QO
  letI : BorelSpace QO := ⟨rfl⟩
  exact actual_Borel_measure_pasting_on_literal_open_subtype (fun i=>(P i).openImage)
    (fun i=>(P i).betaMeasure hω) R hCover
    (fun i j=>(P i).betaMeasure_compatible hω (P j))
    (fun i=>(P i).betaMeasure_supported hω)

theorem actual_original_beta_measure_independent_of_cover [SecondCountableTopology M]
    (hω : ψ.IsSymplectic η) (P : ι→Packet) (P' : κ→Packet) (R : Opens QO)
    (hCover : (actualOriginalCoarseBetaFamilyOpen P:Set QO)=(R:Set QO))
    (hCover' : (actualOriginalCoarseBetaFamilyOpen P':Set QO)=(R:Set QO)) :
    letI := borel QO
    ∀ ν ν' : Measure R,
      (∀ i,(Measure.map (Subtype.val : R→QO) ν).restrict (P i).openImage=(P i).betaMeasure hω) →
      (∀ j,(Measure.map (Subtype.val : R→QO) ν').restrict (P' j).openImage=(P' j).betaMeasure hω) →
      ν=ν' := by
  letI : SecondCountableTopology QO := actual_original_literal_orbit_second_countable μ hμ c
  letI : MeasurableSpace QO := borel QO
  letI : BorelSpace QO := ⟨rfl⟩
  intro ν ν' hν hν'
  let b : R→QO := Subtype.val
  let m := Measure.map b ν
  let m' := Measure.map b ν'
  have hW : ∀ x∈R,∃ U : Opens QO,x∈U ∧ (U:Set QO)⊆R ∧ m.restrict U=m'.restrict U := by
    intro x hx
    have eCover : (⋃ i,((P i).openImage:Set QO))=(R:Set QO) := hCover
    have hx₁ : x∈(⋃ i,((P i).openImage:Set QO)) := by rw [eCover]; exact hx
    have eCover' : (⋃ j,((P' j).openImage:Set QO))=(R:Set QO) := hCover'
    have hx₂ : x∈(⋃ j,((P' j).openImage:Set QO)) := by rw [eCover']; exact hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx₁
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx₂
    let U := (P i).openImage ⊓ (P' j).openImage
    have hIn : (U:Set QO)⊆R := by
      rw [←hCover]
      exact inter_subset_left.trans (subset_iUnion (fun i=>((P i).openImage:Set QO)) i)
    have e₁ : m.restrict U=((P i).betaMeasure hω).restrict U :=
      Measure.restrict_congr_mono inter_subset_left ((hν i).trans ((P i).betaMeasure_supported hω).symm)
    have e₂ : m'.restrict U=((P' j).betaMeasure hω).restrict U :=
      Measure.restrict_congr_mono inter_subset_right ((hν' j).trans ((P' j).betaMeasure_supported hω).symm)
    exact ⟨U,⟨hi,hj⟩,hIn,e₁.trans (((P i).betaMeasure_compatible hω (P' j)).trans e₂.symm)⟩
  have hEq := actual_Borel_agreement_on_entire_open R m m' hW
  have hc := (actual_measure_open_comap_eq_iff_restrict R m m').mpr hEq
  have hb : MeasurableEmbedding b := MeasurableEmbedding.subtype_coe R.isOpen.measurableSet
  change Measure.comap b (Measure.map b ν)=Measure.comap b (Measure.map b ν') at hc
  rwa [hb.comap_map,hb.comap_map] at hc

#print axioms actualOriginalCoarseBetaFamilyOpen
#print axioms actual_original_coarse_beta_family_countable_subcover
#print axioms existsUnique_actual_original_beta_measure_on_covered_open
#print axioms actual_original_beta_measure_independent_of_cover
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing

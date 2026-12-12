import CannasHarness.Chapter30ActualOriginalCoarseBetaCoveredMeasure

/-! Audit the true original orbit topology and the full fixed
normalizations on the entire two-window intersection. Audit a
countable subfamily of actual original opens and global measure
uniqueness on precisely their covered original open. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualBetaBorelGluing.Independent
open Ch30ActualCrossWindow

variable {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [SecondCountableTopology M]
variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} {η : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(D→L[ℝ]ℝ)} {hμ : IsMomentMap ψ η μ}
  {hmul : ContMDiff ((𝓘(ℝ,D)).prod 𝓘(ℝ,D)) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2)}
  {c : D→L[ℝ]ℝ} {ι κ : Type*}
local notation "OQ" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "Packet" => ActualOriginalCoarseBetaWindow ψ η μ hμ hmul c

attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

theorem raw_original_full_coarse_image_intersection
    (hω : ψ.IsSymplectic η) (P P' : Packet) :
    letI := borel OQ
    let B := (P.window.originalOrbitAnchor μ hμ c '' (P.carrier:Set (P.window.Level μ c))) ∩
      (P'.window.originalOrbitAnchor μ hμ c '' (P'.carrier:Set (P'.window.Level μ c)))
    (actualOriginalCoarseBetaMeasure hω μ hμ hmul c P.window P.H P.center P.carrier P.frame).restrict B =
      (actualOriginalCoarseBetaMeasure hω μ hμ hmul c P'.window P'.H P'.center P'.carrier P'.frame).restrict B :=
  P.betaMeasure_compatible hω P'

theorem raw_countable_actual_original_cover_pasted_measure
    (hω : ψ.IsSymplectic η) (P : ι→Packet) (R : Opens OQ)
    (hCover : (⋃ i,((P i).openImage:Set OQ))=(R:Set OQ)) :
    letI := borel OQ
    ∃ I : Set ι,I.Countable ∧ (⋃ i∈I,((P i).openImage:Set OQ))=(R:Set OQ) ∧
      ∃! ν : Measure R,∀ i (B : Set OQ),MeasurableSet B →
        (Measure.map (Subtype.val : R→OQ) ν) (B ∩ ((P i).openImage:Set OQ))=((P i).betaMeasure hω) B := by
  letI : MeasurableSpace OQ := borel OQ
  obtain ⟨I,hI,hU⟩ := actual_original_coarse_beta_family_countable_subcover P
  obtain ⟨ν,hν,hUnique⟩ := existsUnique_actual_original_beta_measure_on_covered_open hω P R hCover
  refine ⟨I,hI,hU.trans hCover,ν,?_,fun ν' hν'=>hUnique ν' ?_⟩
  · intro i B hB
    have h := congrArg (fun τ : Measure OQ=>τ B) (hν i)
    rwa [Measure.restrict_apply hB] at h
  · intro i
    ext B hB
    rw [Measure.restrict_apply hB]
    exact hν' i B hB

theorem raw_pasted_measure_independent_of_original_family
    (hω : ψ.IsSymplectic η) (P : ι→Packet) (P' : κ→Packet) (R : Opens OQ)
    (hCover : (⋃ i,((P i).openImage:Set OQ))=(R:Set OQ))
    (hCover' : (⋃ j,((P' j).openImage:Set OQ))=(R:Set OQ)) :
    letI := borel OQ
    ∀ ν ν' : Measure R,
      (∀ i,(Measure.map (Subtype.val : R→OQ) ν).restrict (P i).openImage=(P i).betaMeasure hω) →
      (∀ j,(Measure.map (Subtype.val : R→OQ) ν').restrict (P' j).openImage=(P' j).betaMeasure hω) →
      ν=ν' :=
  actual_original_beta_measure_independent_of_cover hω P P' R hCover hCover'

#print axioms raw_original_full_coarse_image_intersection
#print axioms raw_countable_actual_original_cover_pasted_measure
#print axioms raw_pasted_measure_independent_of_original_family
end CannasHarness.Smooth.Ch30ActualBetaBorelGluing.Independent

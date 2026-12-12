import CannasHarness.Chapter30ActualRegularSaturatedBandClockSum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualRegularSaturatedRaw
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseCoarea
open Ch30ActualPhaseHaar Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement
open CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "IS" => 𝓘(ℝ,ES)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ)

include hμ in
/-- There is no supplied finite group, phase window, split
containment, invariant open, or supplied regularity on it. -/
theorem raw_actual_regular_point_complete_original_preimage (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD)) :
    ∃ P : ActualBookRegularSaturatedFootprint ψ μ p,
      p∈P.openFootprint ∧
      (∀ y∈P.openFootprint,Surjective (mfderiv IS Iμ μ y : ES→L[ℝ]TD)) ∧
      ((P.data.sliceOpen:Set P.slice)=⋂ k : ψ.stabilizer p,
        (fun x : P.slice=>k•x) ⁻¹' P.data.split.source) ∧
      (∀ (g : G) y,y∈P.openFootprint → ψ.action g y∈P.openFootprint) ∧
      ((fun v : G×P.slice=>ψ.action v.1 (P.window.slice v.2)) ⁻¹' (P.openFootprint:Set M) =
        (univ:Set G) ×ˢ (P.data.sliceOpen:Set P.slice)) := by
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  obtain ⟨P⟩ := exists_actual_book_regular_saturated_footprint hμ p hR hᵐ
  refine ⟨P,P.center_mem,fun _ hy=>P.regular hy,P.data.slice_eq,P.data.saturated,?_⟩
  rw [←show P.window.ambient=(fun v : G×P.slice=>ψ.action v.1 (P.window.slice v.2))
    from funext P.window.ambient_apply]
  exact P.data.complete_preimage

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

omit [T2Space M] in
theorem raw_actual_selected_level_uses_canonical_beta
    {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p)
    (hω : ψ.IsSymplectic w) (A : Set M) (hA : MeasurableSet A) (hS : A⊆P.openFootprint)
    (c : TD) {m : ℕ} (e : RealCoordinates (2*m)≃L[ℝ]ActualStandardLevelCoordinates P.model TD)
    (x : P.window.Level μ c) (U : Opens (P.window.Level μ c))
    (hU : letI := P.window.levelChart μ c hμ hᵐ
      (U:Set (P.window.Level μ c))⊆(chartAt (ActualStandardLevelCoordinates P.model TD) x).source) :
    letI := P.window.levelChart μ c hμ hᵐ
    letI := P.window.levelIsManifold μ c hμ hᵐ
    letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
    (P.selectedBeta hμ A c).restrict U =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hᵐ P.window c) e x U).restrict
        {z : P.window.Level μ c | P.window.slice z.val∈A} :=
  P.selectedBeta_on_chart hμ hω A hA hS c e x U hU

variable [DecidableEq I] [SecondCountableTopology M]

/-- The full finite raw stabilizer cardinal is visible in
the Borel law; it is not an effective slice group order. -/
theorem raw_actual_regular_point_footprint_Borel_mass
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (p : M)
    (hR : Surjective (mfderiv IS Iμ μ p : ES→L[ℝ]TD)) :
    ∃ P : ActualBookRegularSaturatedFootprint ψ μ p,p∈P.openFootprint ∧
      ∀ V : Set TD,MeasurableSet V →
        Measure.map μ (η.measure.restrict P.openFootprint) V =
          ∫⁻ c in V,(Nat.card (ψ.stabilizer p):ℝ≥0∞)⁻¹ *
            (letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
             P.selectedBeta hμ P.openFootprint c univ) ∂(actualCoareaContinuousDualBasis bᵖ).addHaar := by
  letI : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold I
  obtain ⟨P⟩ := exists_actual_book_regular_saturated_footprint hμ p hR hᵐ
  exact ⟨P,P.center_mem,fun V hV=>P.normalizedClock_Borel_mass hμ η hω V hV⟩

/-- An actual attained regular band, not a prescribed cover
or a merely a.e. covering: exact Borel ownership on every
original point and the common marked-Haar original measure. -/
theorem raw_actual_regular_band_exact_borel_clock_sum
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (J : Set TD) (hJ : MeasurableSet J)
    (hReg : ∀ x : M,μ x∈J → Surjective (mfderiv IS Iμ μ x : ES→L[ℝ]TD))
    (hT : (μ ⁻¹' J).Nonempty) :
    ∃ O : ActualBookRegularSaturatedBandOwners ψ μ J,
      O.piece=disjointed (fun i=>((O.packet i).openFootprint:Set M)∩μ ⁻¹' J) ∧
      Pairwise (Disjoint on O.piece) ∧ (⋃ i,O.piece i)=μ ⁻¹' J ∧
      (∀ (i : ℕ) (g : G) (p : M),p∈O.piece i → ψ.action g p∈O.piece i) ∧
      ∀ V : Set TD,MeasurableSet V →
        Measure.map μ (η.measure.restrict (μ ⁻¹' J)) V =
          ∫⁻ c in V,(∑' i,(O.packet i).normalizedClock hμ (O.piece i) c)
            ∂(actualCoareaContinuousDualBasis bᵖ).addHaar := by
  obtain h0|⟨O,_,hO⟩ := actual_original_regular_band_saturated_clock_decomposition hμ η hω hJ hReg
  · exact (hT.ne_empty h0.1).elim
  · refine ⟨O,O.piece_selection,O.disjoint_pieces,O.whole_band,O.piece_saturated,?_⟩
    intro V hV
    have he := congrArg (fun ν : Measure TD=>ν V) hO
    rw [withDensity_apply _ hV] at he
    exact he

#print axioms raw_actual_regular_point_complete_original_preimage
#print axioms raw_actual_selected_level_uses_canonical_beta
#print axioms raw_actual_regular_point_footprint_Borel_mass
#print axioms raw_actual_regular_band_exact_borel_clock_sum
end CannasHarness.Smooth.Ch30ActualRegularSaturatedRaw

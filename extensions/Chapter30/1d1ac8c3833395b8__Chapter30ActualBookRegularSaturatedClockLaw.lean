import CannasHarness.Chapter30ActualBookRegularSaturatedFootprint

/-! Exact normalized Borel mass on each constructed regular
footprint, and on every saturated Borel subpiece of it. The
inner beta measure is the true original slice-level measure:
its restrictions are compared to the canonical beta chart,
before taking the literal finite covering degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualPhaseHaar
open Ch30ActualCoarseBetaAgreement Ch30ActualIsotropyBetaRefinement
open Ch30FiniteCoverVolume CannasHarness.Chapter29StandardCircleProductManifold

attribute [local instance] ActualBookRegularSaturatedFootprint.normedModel
  ActualBookRegularSaturatedFootprint.realModel ActualBookRegularSaturatedFootprint.finiteModel
  ActualBookRegularSaturatedFootprint.topSlice ActualBookRegularSaturatedFootprint.chartSlice
  ActualBookRegularSaturatedFootprint.smoothSlice ActualBookRegularSaturatedFootprint.hausdorffSlice
  ActualBookRegularSaturatedFootprint.countableSlice
  ActualBookRegularSaturatedFootprint.actionH

variable {I : Type} [Fintype I] {M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I
local notation "hᵐ" => (actualStockPhaseMulSmooth (I:=I))
local notation "bᵖ" => (actualStockMarkedPhaseBasis (I:=I))
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ)
  {p : M} (P : ActualBookRegularSaturatedFootprint ψ μ p)

def ActualBookRegularSaturatedFootprint.selectedBeta (A : Set M) (c : TD) :
    letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
    Measure (P.window.Level μ c) :=
  actualCoareaCanonicalClockSectionMeasure P.window μ hμ hᵐ P.data.split P.data.first_eq
    (Module.finBasis ℝ (ActualStandardLevelCoordinates P.model TD))
    (actualCoareaSaturatedCoordinates P.window P.data.split A) c

def ActualBookRegularSaturatedFootprint.normalizedClock (A : Set M) (c : TD) : ℝ≥0∞ :=
  letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
  (Nat.card (ψ.stabilizer p):ℝ≥0∞)⁻¹ * P.selectedBeta hμ A c univ

variable [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

/-- For any native stock chart, the genuine level measure
constructed by this footprint agrees with the original beta
measure on precisely the original selected level subset. -/
theorem ActualBookRegularSaturatedFootprint.selectedBeta_on_chart
    (hω : ψ.IsSymplectic w) (A : Set M) (hA : MeasurableSet A) (hSub : A⊆P.openFootprint)
    (c : TD) {m : ℕ} (e : RealCoordinates (2*m)≃L[ℝ]ActualStandardLevelCoordinates P.model TD)
    (q : P.window.Level μ c) (U : Opens (P.window.Level μ c))
    (hU : letI := P.window.levelChart μ c hμ hᵐ
      (U:Set (P.window.Level μ c))⊆(chartAt (ActualStandardLevelCoordinates P.model TD) q).source) :
    letI := P.window.levelChart μ c hμ hᵐ
    letI := P.window.levelIsManifold μ c hμ hᵐ
    letI : MeasurableSpace (P.window.Level μ c) := borel (P.window.Level μ c)
    (P.selectedBeta hμ A c).restrict U =
      (actualBetaNativeWindowMeasure (actualOriginalWindowBeta hω μ hμ hᵐ P.window c) e q U).restrict
        {x : P.window.Level μ c | P.window.slice x.val∈A} := by
  letI : MeasurableSpace P.slice := borel P.slice
  letI : BorelSpace P.slice := ⟨rfl⟩
  let d := Module.finBasis ℝ (ActualStandardLevelCoordinates P.model TD)
  have hC := actual_coarea_saturated_coordinates_borel P.window P.data.split A hA
  have hh := actual_coarea_canonical_clock_section_restrict_eq P.window μ hμ hᵐ P.data.split
    P.data.first_eq d (actualCoareaSaturatedCoordinates P.window P.data.split A) hC c hω e q U hU
  rw [actual_coarea_saturated_clock_slice_image P.window μ P.data.split P.data.first_eq A
    (P.data.subset_window_and_split A hSub).2 c] at hh
  exact hh

variable [DecidableEq I] [SecondCountableTopology M]

theorem ActualBookRegularSaturatedFootprint.normalizedClock_measure
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (A : Set M) (hA : MeasurableSet A) (hSub : A⊆P.openFootprint)
    (hInv : actualCoareaSaturatedOriginalSet (ψ:=ψ) A) :
    Measurable (P.normalizedClock hμ A) ∧
    Measure.map μ (η.measure.restrict A) =
      (actualCoareaContinuousDualBasis bᵖ).addHaar.withDensity (P.normalizedClock hμ A) := by
  letI : MeasurableSpace P.slice := borel P.slice
  letI : BorelSpace P.slice := ⟨rfl⟩
  letI : Finite (ψ.stabilizer p) := P.finiteH
  letI : Fintype (ψ.stabilizer p) := Fintype.ofFinite _
  letI deck := actualDiagonalSliceAction (S:=P.slice) (ψ.stabilizer p)
  letI : SMul (ψ.stabilizer p) (G×P.slice) := deck.toSMul
  have hCov : IsQuotientCoveringMap P.window.projection (ψ.stabilizer p) := P.deck
  let d := Module.finBasis ℝ (ActualStandardLevelCoordinates P.model TD)
  obtain ⟨hAO,hSplit⟩ := P.data.subset_window_and_split A hSub
  have hLaw := actual_original_saturated_split_clock_measure P.window P.data.split μ hμ
    P.data.first_eq d hCov η hω A hA hAO hInv hSplit
  have e : P.normalizedClock hμ A = fun c=>(Fintype.card (ψ.stabilizer p):ℝ≥0∞)⁻¹ *
      actualCoareaSaturatedSplitClockMass P.window P.data.split μ hμ P.data.first_eq d A c := by
    funext c
    simp only [ActualBookRegularSaturatedFootprint.normalizedClock,Nat.card_eq_fintype_card]
    rfl
  rw [e]
  exact ⟨measurable_const.mul hLaw.1,hLaw.2⟩

/-- No supplied open/split containment is needed for the
constructed saturated footprint itself. This is the exact
original Borel formula, with the full literal point stabilizer. -/
theorem ActualBookRegularSaturatedFootprint.normalizedClock_Borel_mass
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (V : Set TD) (hV : MeasurableSet V) :
    Measure.map μ (η.measure.restrict P.openFootprint) V =
      ∫⁻ c in V,P.normalizedClock hμ P.openFootprint c ∂(actualCoareaContinuousDualBasis bᵖ).addHaar := by
  rw [(P.normalizedClock_measure hμ η hω P.openFootprint P.openFootprint.isOpen.measurableSet
    Subset.rfl P.data.saturated).2,withDensity_apply _ hV]

#print axioms ActualBookRegularSaturatedFootprint.selectedBeta
#print axioms ActualBookRegularSaturatedFootprint.normalizedClock
#print axioms ActualBookRegularSaturatedFootprint.selectedBeta_on_chart
#print axioms ActualBookRegularSaturatedFootprint.normalizedClock_measure
#print axioms ActualBookRegularSaturatedFootprint.normalizedClock_Borel_mass
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

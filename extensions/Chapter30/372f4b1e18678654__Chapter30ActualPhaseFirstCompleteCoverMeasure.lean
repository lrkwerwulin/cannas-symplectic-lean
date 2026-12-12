import CannasHarness.Chapter30ActualPhaseFirstCompleteBorelPartition

/-! Complete finite-window phase-first formula. Sum the actual
upstairs owned sheets before dividing by the true covering
degree. The original set can be ANY Borel subset of the
literal footprint. No quotient reduced volume, phase
period normalization or whole original band is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualCoverLiouville

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,B)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G=>t.1*t.2))
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))
  [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (G×X)] [BorelSpace (G×X)]

def actualCoareaOwnedWindowDensity (Q : ℕ→ActualCoareaPhaseWindowData W μ I J)
    (A : Set M) (i : ℕ) : TD→ℝ≥0∞ :=
  (actualCoareaOriginalPhaseFirstDensity W (Q i).phase (Q i).split μ hμ hmul (Q i).first b d)
    (actualCoareaOwnedParameters Q A i)

def actualCoareaCompleteCoverDensity (Q : ℕ→ActualCoareaPhaseWindowData W μ I J)
    (A : Set M) (e : ℕ) (c : TD) : ℝ≥0∞ :=
  (e:ℝ≥0∞)⁻¹ * ∑' i, actualCoareaOwnedWindowDensity W μ hμ hmul b d Q A i c

theorem actual_coarea_owned_window_density_measurable
    (hω : ψ.IsSymplectic w) (Q : ℕ→ActualCoareaPhaseWindowData W μ I J)
    (A : Set M) (hA : MeasurableSet A) (i : ℕ) :
    Measurable (actualCoareaOwnedWindowDensity W μ hμ hmul b d Q A i) :=
  actual_original_coarea_phase_first_density_measurable W (Q i).phase (Q i).split μ hμ hmul
    (Q i).first b d hω (Q i).order (Q i).stockCenter (Q i).domain (Q i).domain.isOpen
    (Q i).domain_nested (Q i).stock_nested (actualCoareaOwnedParameters Q A i)
    (actual_coarea_owned_parameters_measurable Q A hA i) (actual_coarea_owned_parameters_domain Q A i)

theorem actual_coarea_complete_cover_density_measurable
    (hω : ψ.IsSymplectic w) (Q : ℕ→ActualCoareaPhaseWindowData W μ I J)
    (A : Set M) (hA : MeasurableSet A) (e : ℕ) :
    Measurable (actualCoareaCompleteCoverDensity W μ hμ hmul b d Q A e) :=
  measurable_const.mul (Measurable.tsum
    (actual_coarea_owned_window_density_measurable W μ hμ hmul b d hω Q A hA))

variable {H : Type*} [Group H] [Fintype H] [MulAction H (G×X)]
  (hCov : IsQuotientCoveringMap W.projection H)
  [SecondCountableTopology M] [LindelofSpace (G×X)]

include hCov in
theorem actual_original_phase_first_measure_on_complete_finite_footprint
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w)
    (Q : ℕ→ActualCoareaPhaseWindowData W μ I J) (hQ : (⋃ i,(Q i).sourceOpen:Set (G×X))=univ)
    (A : Set M) (hA : MeasurableSet A) (hAO : A⊆W.image) :
    Measure.map μ (η.measure.restrict A) =
      ((actualCoareaContinuousDualBasis b).addHaar).withDensity
        (actualCoareaCompleteCoverDensity W μ hμ hmul b d Q A (Fintype.card H)) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP W.projection W.localDiff
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP W.projection W.localDiff
  let F := W.ambient
  let f := μ∘F
  let hμm : Measurable μ := hμ.smooth.continuous.measurable
  obtain ⟨τ,hSheet,hDivide⟩ := exists_actual_phase_cover_Liouville_sheet_and_complete_preimage W hCov w η μ hμm
  let ν := (actualCoareaContinuousDualBasis b).addHaar
  let Bn := actualCoareaOwnedUpstairs Q A
  let α := actualCoareaOwnedWindowDensity W μ hμ hmul b d Q A
  have hα : ∀ i,Measurable (α i) :=
    actual_coarea_owned_window_density_measurable W μ hμ hmul b d hω Q A hA
  have hEach (i : ℕ) : Measure.map f (τ.measure.restrict (Bn i))=ν.withDensity (α i) := by
    change Measure.map f (τ.measure.restrict (actualCoareaOwnedUpstairs Q A i))=ν.withDensity (α i)
    rw [←actual_coarea_owned_parameters_image Q A i]
    exact actual_upstairs_sheet_moment_eq_phase_first (Q i).phase (Q i).split W μ hμ hmul
      (Q i).first b d η τ.measure hSheet hω (Q i).order (Q i).stockCenter
      (Q i).domain (Q i).domain.isOpen (Q i).domain_nested (Q i).original_inj (Q i).stock_nested
      (actualCoareaOwnedParameters Q A i) (actual_coarea_owned_parameters_measurable Q A hA i)
      (actual_coarea_owned_parameters_domain Q A i)
  have hPart : τ.measure.restrict (F ⁻¹' A) = Measure.sum (fun i=>τ.measure.restrict (Bn i)) := by
    change τ.measure.restrict (W.ambient ⁻¹' A) = _
    rw [←actual_coarea_owned_upstairs_union Q hQ A]
    exact Measure.restrict_iUnion (actual_coarea_owned_upstairs_disjoint Q A)
      (actual_coarea_owned_upstairs_measurable Q A hA)
  have hf : Measurable f := hμm.comp W.ambient_localDiff.contMDiff.continuous.measurable
  have hClockSum : Measure.map f (τ.measure.restrict (F ⁻¹' A))=
      Measure.sum (fun i=>ν.withDensity (α i)) := by
    rw [hPart,Measure.map_sum hf.aemeasurable]
    exact congrArg Measure.sum (funext hEach)
  let Total (c : TD) := ∑' i, α i c
  have hTotal : Measurable Total := Measurable.tsum hα
  have hDensity : Measure.sum (fun i=>ν.withDensity (α i))=ν.withDensity Total := by
    ext V hV
    rw [Measure.sum_apply _ hV,withDensity_apply _ hV]
    simp_rw [withDensity_apply _ hV]
    exact (lintegral_tsum (fun i=>(hα i).aemeasurable)).symm
  have hD := hDivide A hA hAO
  change Measure.map μ (η.measure.restrict A) = ν.withDensity ((Fintype.card H:ℝ≥0∞)⁻¹ • Total)
  rw [hD,hClockSum,hDensity,withDensity_smul _ hTotal]

variable [IsManifold 𝓘(ℝ,D) ∞ G] [Nonempty (G×X)]

include hCov in
/-- The countable sheet family exists independently of the choice
of original Borel subset. Each such subset is restricted before
the exact full-preimage decomposition. -/
theorem exists_actual_original_complete_finite_footprint_phase_first_law
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) :
    ∃ Q : ℕ→ActualCoareaPhaseWindowData W μ I J,
      (⋃ i,(Q i).sourceOpen:Set (G×X))=univ ∧
      ∀ A : Set M, MeasurableSet A → A⊆W.image →
        Measurable (actualCoareaCompleteCoverDensity W μ hμ hmul b d Q A (Fintype.card H)) ∧
        Measure.map μ (η.measure.restrict A) =
          ((actualCoareaContinuousDualBasis b).addHaar).withDensity
            (actualCoareaCompleteCoverDensity W μ hμ hmul b d Q A (Fintype.card H)) := by
  obtain ⟨Q,hQ⟩ := exists_actual_coarea_countable_open_upstairs_cover W μ hμ hmul b d
  refine ⟨Q,hQ,fun A hA hAO=>⟨actual_coarea_complete_cover_density_measurable W μ hμ hmul b d hω
    Q A hA _,?_⟩⟩
  exact actual_original_phase_first_measure_on_complete_finite_footprint W μ hμ hmul b d hCov
    η hω Q hQ A hA hAO

#print axioms actual_coarea_owned_window_density_measurable
#print axioms actual_coarea_complete_cover_density_measurable
#print axioms actual_original_phase_first_measure_on_complete_finite_footprint
#print axioms exists_actual_original_complete_finite_footprint_phase_first_law
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

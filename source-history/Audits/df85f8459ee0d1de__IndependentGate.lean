import CannasHarness.Chapter30ActualRegularBookCoverLiouville

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualCoverLiouville
open CannasHarness.Smooth.Ch30ActualNativeOrbitWindow
open CannasHarness.Smooth.Ch30FiniteStabilizerChart
open CannasHarness.Smooth.Ch30FiniteCoverVolume
namespace CannasActualOriginalCoverLiouvilleAudit

section Common
variable {B H E P N : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace N] [ChartedSpace E N]

theorem raw_common_atlas_does_not_change_native_structures
    (I : ModelWithCorners ℝ B H) (q : P→N)
    (hq : IsLocalDiffeomorph I 𝓘(ℝ,E) ∞ q)
    [IsManifold 𝓘(ℝ,E) ∞ N] :
    (letI := actualCoverAdaptedChartedSpace I q hq
     ContMDiff I 𝓘(ℝ,E) ∞ (id : P→P) ∧ ContMDiff 𝓘(ℝ,E) I ∞ (id : P→P) ∧
       IsLocalDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ q) := by
  letI := actualCoverAdaptedChartedSpace I q hq
  exact ⟨(actual_cover_adapted_identity_smooth_both I q hq).1,
    (actual_cover_adapted_identity_smooth_both I q hq).2,
    actual_cover_adapted_local_diffeomorph I q hq⟩
end Common

section Borel
variable {P N : Type*} [TopologicalSpace P] [TopologicalSpace N]
  [MeasurableSpace P] [BorelSpace P] [MeasurableSpace N] [BorelSpace N]

theorem raw_independent_lift_exact_without_finite_degree [LindelofSpace P]
    (q : P→N) (ν : Measure N) (hq : IsLocalHomeomorph q) :
    ∃ η : Measure P, ∀ S : Set P, MeasurableSet S → InjOn q S →
      η S=ν (q '' S) :=
  exists_actual_local_homeomorph_borel_measure_lift q ν hq
end Borel

section Ambient
variable {n : ℕ} {B H P M K Y : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] [MeasurableSpace P] [BorelSpace P] [LindelofSpace P]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [Group K] [Fintype K] [MulAction K P] [MeasurableSpace Y]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem raw_exact_mass_for_Borel_test_in_original_ambient
    (I : ModelWithCorners ℝ B H) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (O : Opens M) [LindelofSpace O] (q : P→O) (hq : IsLocalDiffeomorph I IE ∞ q)
    (hCov : IsQuotientCoveringMap q K) (μ : M→Y) (hμ : Measurable μ) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) I q hq (actual_dh_original_open_symplectic (n:=n) w O)
    ∃ ηUp : LiouvilleMeasure wUp,
      wUp.form=Form.pullback (E:=ES) (F:=ES) ((Subtype.val : O→M) ∘ q) w.form ∧
      ∀ T : Set Y, MeasurableSet T →
        ηUp.measure ((μ ∘ (Subtype.val : O→M) ∘ q) ⁻¹' T)=
          (Fintype.card K:ℝ≥0∞) * η.measure (μ ⁻¹' T ∩ O) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  obtain ⟨ηUp,hF,_,hD⟩ := exists_actual_original_open_cover_signed_Liouville (n:=n)
    I w η O q hq hCov μ hμ
  have hqB : Measurable q := hq.contMDiff.continuous.measurable
  refine ⟨ηUp,hF,fun T hT=>?_⟩
  have ht := congrArg (fun m : Measure Y=>m T) hD
  rwa [Measure.map_apply (hμ.comp (measurable_subtype_coe.comp hqB)) hT,
    Measure.smul_apply,Measure.map_apply hμ hT,Measure.restrict_apply (hμ hT),smul_eq_mul] at ht
end Ambient

section Original
variable {n : ℕ} {G D M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [IsManifold 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
local notation "ID" => 𝓘(ℝ,D)
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem raw_book_regular_inputs_suffice_for_the_cover_and_its_actual_measure
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (p : M) [Fintype (ψ.stabilizer p)]
    (hR : Surjective (mfderiv IE Iμ μ p : ES→L[ℝ]TD))
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2)) :
    letI := actualBookRegularAction ψ
    letI : MeasurableSpace TD := borel TD
    ∃ (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=ES) p) (V : Opens A.slice)
      (W : Opens V),
      ∃ hO : IsOpen (actualSliceOrbitImage (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)),
        letI : ChartedSpace A.normal W := actualNativeTwoOpenLevelsChart (E:=A.normal) V W
        letI : MeasurableSpace (G×W) := borel (G×W)
        let O : Opens M := ⟨_,hO⟩
        letI : ChartedSpace ES O := TopologicalSpace.Opens.instChartedSpace (H:=ES) O
        let Q : G×W→O := actualSliceOrbitProjection (G:=G) (A.inclusion ∘ (Subtype.val : V→A.slice)) (W:Set V)
        ψ.orbit p⊆(O:Set M) ∧ IsCoveringMap Q ∧
        ∃ hQ : IsLocalDiffeomorph ((ID).prod 𝓘(ℝ,A.normal)) IE ∞ Q,
          letI := actualCoverAdaptedChartedSpace (E:=ES) ((ID).prod 𝓘(ℝ,A.normal)) Q hQ
          letI : IsManifold IE ∞ (G×W) := actual_cover_adapted_isManifold _ Q hQ
          let wUp := actualCoverAdaptedSignedPullback (n:=n) ((ID).prod 𝓘(ℝ,A.normal)) Q hQ
            (actual_dh_original_open_symplectic (n:=n) w O)
          ∃ ηUp : LiouvilleMeasure wUp,
            wUp.form=Form.pullback (E:=ES) (F:=ES) ((Subtype.val : O→M) ∘ Q) w.form ∧
              Measure.map (μ ∘ (Subtype.val : O→M) ∘ Q) ηUp.measure=
                (Fintype.card (ψ.stabilizer p):ℝ≥0∞) • Measure.map μ (η.measure.restrict O) := by
  letI := actualBookRegularAction ψ
  letI : MeasurableSpace TD := borel TD
  obtain ⟨A,V,W,hO,hOrb,hCov,hQ,ηUp,hF,_,hμD⟩ :=
    exists_actual_book_regular_cover_signed_Liouville (n:=n) ψ w η μ hμ p hR hmul
  exact ⟨A,V,W,hO,hOrb,hCov,hQ,ηUp,hF,hμD⟩
end Original

#print axioms raw_common_atlas_does_not_change_native_structures
#print axioms raw_independent_lift_exact_without_finite_degree
#print axioms raw_exact_mass_for_Borel_test_in_original_ambient
#print axioms raw_book_regular_inputs_suffice_for_the_cover_and_its_actual_measure
end CannasActualOriginalCoverLiouvilleAudit

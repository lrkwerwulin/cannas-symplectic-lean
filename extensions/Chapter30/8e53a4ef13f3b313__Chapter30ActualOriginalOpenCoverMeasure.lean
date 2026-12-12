import CannasHarness.Chapter30ActualCoverLiftIsLiouville
import CannasHarness.Chapter30ActualFiniteSliceMomentDensity

/-! The actual common-coordinate source measure of a finite native
cover over an open original piece is signed pullback Liouville,
and pushes to the LITERAL original ambient restricted measure.
No source measure or upstairs moment-density law is given. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2550000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualCoverLiouville
open Ch30FiniteCoverVolume
open CannasHarness

variable {n : ℕ} {B H P M K : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace H]
  [TopologicalSpace P] [ChartedSpace H P] [MeasurableSpace P] [BorelSpace P] [LindelofSpace P]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [Group K] [Fintype K] [MulAction K P]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)

theorem exists_actual_original_open_cover_signed_Liouville
    (I : ModelWithCorners ℝ B H) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (O : Opens M) [LindelofSpace O] (q : P→O) (hq : IsLocalDiffeomorph I IE ∞ q)
    (hCov : IsQuotientCoveringMap q K)
    {Y : Type*} [MeasurableSpace Y] (μ : M→Y) (hμ : Measurable μ) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
    letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
    let wO := actual_dh_original_open_symplectic (n:=n) w O
    let wUp := actualCoverAdaptedSignedPullback (n:=n) I q hq wO
    ∃ ηUp : LiouvilleMeasure wUp,
      wUp.form=Form.pullback (E:=ES) (F:=ES) ((Subtype.val : O→M) ∘ q) w.form ∧
      Measure.map ((Subtype.val : O→M) ∘ q) ηUp.measure=
        (Fintype.card K:ℝ≥0∞) • η.measure.restrict O ∧
      Measure.map (μ ∘ (Subtype.val : O→M) ∘ q) ηUp.measure=
        (Fintype.card K:ℝ≥0∞) • Measure.map μ (η.measure.restrict O) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) I q hq
  letI : IsManifold IE ∞ P := actual_cover_adapted_isManifold I q hq
  let wO := actual_dh_original_open_symplectic (n:=n) w O
  let ν := actual_dh_original_open_liouville (n:=n) w η O
  have hCard (x : O) : Nonempty ((q ⁻¹' {x}) ≃ Fin (Fintype.card K)) := by
    obtain ⟨u,hu⟩ := hCov.toIsQuotientMap.surjective x
    exact ⟨(hCov.fiberEquivGroup (⟨u,hu⟩ : q ⁻¹' {x})).trans (Fintype.equivFin K)⟩
  obtain ⟨ηUp,_,hD⟩ := exists_actual_adapted_cover_Liouville_with_degree (n:=n) I q hq wO ν
    hCov.isCoveringMap (Fintype.card K) hCard
  let j : O→M := Subtype.val
  have hj : ContMDiff IE IE ∞ j := contMDiff_subtype_val
  have hqS : ContMDiff IE IE ∞ q := (actual_cover_adapted_local_diffeomorph I q hq).contMDiff
  have hF : (actualCoverAdaptedSignedPullback (n:=n) I q hq wO).form=Form.pullback (E:=ES) (F:=ES) (j ∘ q) w.form :=
    (actual_native_cover_form_pullback_comp q j hqS hj w.form).symm
  have hPush : Measure.map (j ∘ q) ηUp.measure=(Fintype.card K:ℝ≥0∞) • η.measure.restrict O := by
    rw [←Measure.map_map measurable_subtype_coe hqS.continuous.measurable,hD,Measure.map_smul]
    exact congrArg (fun m : Measure M => (Fintype.card K:ℝ≥0∞) • m)
      (actual_dh_original_open_liouville_map (n:=n) w η O)
  refine ⟨ηUp,hF,hPush,?_⟩
  change Measure.map (μ ∘ (j ∘ q)) ηUp.measure=_
  rw [←Measure.map_map hμ (measurable_subtype_coe.comp hqS.continuous.measurable),hPush,Measure.map_smul]

#print axioms exists_actual_original_open_cover_signed_Liouville
end CannasHarness.Smooth.Ch30ActualCoverLiouville

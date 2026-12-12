import CannasHarness.Chapter30ActualOriginalClockPhaseFirst
import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure

/-! Keep the same literal upstairs signed Liouville measure in
its two distinct roles: on one injective Borel sheet it equals
the original sheet mass, without a divisor; on the true full
preimage of an original Borel set the full finite deck degree
is required. No partial piece is declared a full preimage. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30FiniteStabilizerChart Ch30ActualCoverLiouville
open Ch30ActualFreePhaseReduction Ch30FiniteCoverVolume

section Restriction
variable {S M Y : Type*} [MeasurableSpace S] [MeasurableSpace M] [MeasurableSpace Y]

/-- Division is for a complete original preimage, as a measure
identity (so it also applies when some masses are infinite). -/
theorem actual_finite_degree_divide_complete_preimage
    (F : S→M) (hF : Measurable F) (μ : M→Y) (hμ : Measurable μ)
    (τ : Measure S) (ν : Measure M) (O : Set M) (e : ℕ) (he : e≠0)
    (hDegree : Measure.map F τ=(e:ℝ≥0∞) • ν.restrict O)
    (A : Set M) (hA : MeasurableSet A) (hAO : A⊆O) :
    Measure.map μ (ν.restrict A) =
      (e:ℝ≥0∞)⁻¹ • Measure.map (μ∘F) (τ.restrict (F ⁻¹' A)) := by
  have hFull : Measure.map F (τ.restrict (F ⁻¹' A)) = (e:ℝ≥0∞) • ν.restrict A := by
    rw [←Measure.restrict_map hF hA,hDegree,Measure.restrict_smul,Measure.restrict_restrict_of_subset hAO]
  rw [←Measure.map_map hμ hF,hFull,Measure.map_smul,smul_smul]
  have he0 : (e:ℝ≥0∞)≠0 := by exact_mod_cast he
  rw [ENNReal.inv_mul_cancel he0 (ENNReal.natCast_ne_top e),one_smul]
end Restriction

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,B)

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  {H : Type*} [Group H] [MulAction H (G×X)]
  (hCov : IsQuotientCoveringMap W.projection H)

omit [IsManifold IS ∞ M] in
include hCov in
/-- For the actual deck action, invariance is sufficient for an
upstairs set to be the complete preimage of its image. In
particular no small injective sheet passes this criterion
merely because its projection is open. -/
theorem actual_phase_cover_invariant_eq_complete_preimage
    (S : Set (G×X)) (hS : ∀ h : H,∀ x∈S,h•x∈S) :
    W.ambient ⁻¹' (W.ambient '' S)=S := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    have hq : W.projection x=W.projection y := Subtype.ext he.symm
    obtain ⟨g,hg⟩ := hCov.apply_eq_iff_mem_orbit.mp hq
    exact hg ▸ hS g y hy
  · intro hx
    exact ⟨x,hx,rfl⟩

variable [Fintype H] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace (G×X)] [BorelSpace (G×X)]
  [LindelofSpace (G×X)]

include hCov in
theorem exists_actual_phase_cover_Liouville_sheet_and_complete_preimage
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    {Y : Type*} [MeasurableSpace Y] (μ : M→Y) (hμ : Measurable μ) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP W.projection W.localDiff
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP W.projection W.localDiff
    let wO := actual_dh_original_open_symplectic w W.image
    ∃ τ : LiouvilleMeasure (actualCoverAdaptedSignedPullback IP W.projection W.localDiff wO),
      (∀ S : Set (G×X),MeasurableSet S → InjOn W.ambient S →
        τ.measure S=η.measure (W.ambient '' S)) ∧
      ∀ A : Set M, MeasurableSet A → A⊆W.image →
        Measure.map μ (η.measure.restrict A) =
          (Fintype.card H:ℝ≥0∞)⁻¹ • Measure.map (μ∘W.ambient)
            (τ.measure.restrict (W.ambient ⁻¹' A)) := by
  let q := W.projection
  let O := W.image
  let j : O→M := Subtype.val
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q W.localDiff
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q W.localDiff
  let wO := actual_dh_original_open_symplectic w O
  let ν := actual_dh_original_open_liouville w η O
  let Dg := Fintype.card H
  have hCard (x : O) : Nonempty ((q ⁻¹' {x}) ≃ Fin Dg) := by
    obtain ⟨u,hu⟩ := hCov.toIsQuotientMap.surjective x
    exact ⟨(hCov.fiberEquivGroup (⟨u,hu⟩ : q ⁻¹' {x})).trans (Fintype.equivFin H)⟩
  obtain ⟨τ,hS,hD⟩ := exists_actual_adapted_cover_Liouville_with_degree IP q W.localDiff wO ν
    hCov.isCoveringMap Dg hCard
  have hEmb : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe O.2.measurableSet
  have hQ : Measurable q := W.localDiff.contMDiff.continuous.measurable
  have hdeg : Measure.map W.ambient τ.measure = (Dg:ℝ≥0∞) • η.measure.restrict O := by
    change Measure.map (j∘q) τ.measure=_
    rw [←Measure.map_map hEmb.measurable hQ,hD,Measure.map_smul,actual_dh_original_open_liouville_map]
  refine ⟨τ,?_,fun A hA hAO=>?_⟩
  · intro S hSm hInj
    have hqInj : InjOn q S := fun _ hx _ hy he=>hInj hx hy (congrArg j he)
    rw [hS S hSm hqInj]
    change Measure.comap j η.measure (q '' S) = _
    rw [hEmb.comap_apply,Set.image_image]
    rfl
  · exact actual_finite_degree_divide_complete_preimage W.ambient (hEmb.measurable.comp hQ) μ hμ
      τ.measure η.measure O Dg (Fintype.card_ne_zero) hdeg A hA hAO

#print axioms actual_finite_degree_divide_complete_preimage
#print axioms actual_phase_cover_invariant_eq_complete_preimage
#print axioms exists_actual_phase_cover_Liouville_sheet_and_complete_preimage
end CannasHarness.Smooth.Ch30ActualPhaseCoarea

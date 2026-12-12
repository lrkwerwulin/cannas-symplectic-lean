import CannasHarness.Chapter30ActualNativePhaseReducedTangentForm
import CannasHarness.Chapter30ActualSignedPhaseCoverHamiltonian
import CannasHarness.Chapter30ActualPhaseProjectionEverywhereRegular

/-! On the same literal original phase cover, the genuine reduced
tangent two-form is nondegenerate and alternating at every upstairs
point. Both tangent submodules are the actual native jets, not supplied
models. This is pointwise, not a smooth reduced-volume theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualPhaseTangentReduction
open Ch30ActualFreePhaseReduction Ch30ActualCoverLiouville Ch30FiniteCoverVolume
open Ch30IndependentUpstairsDensity

variable {n : ℕ} {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace G] [ChartedSpace D G] [TopologicalSpace X] [ChartedSpace B X]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)

theorem actual_signed_phase_cover_reduced_tangent_alternating_nd
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    let f := μ∘(Subtype.val : O→M)∘q
    ∃ hHam : IsMomentMap Ψ wUp f, ∀ p : G×X,
      let β := actualNativePhaseReducedTangentForm Ψ wUp f hHam p
      β.IsAlt ∧ (∀ u, (∀ v,β u v=0) → u=0) := by
  let j : O→M := Subtype.val
  let F := j∘q
  let f := μ∘F
  have hj : IsLocalDiffeomorph IE IE ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IP IE ∞ F := fun p=>(hq p).comp IE M (hj (q p))
  have hF' : IsLocalDiffeomorph IP IE ∞ (fun t : G×X=>ψ.action t.1 (s t.2)) := hPhase ▸ hF
  have hRank (p : G×X) : Surjective (mfderiv IE Iμ μ (F p) : ES→L[ℝ]TD) := by
    change F=_ at hPhase
    rw [hPhase]
    exact actual_original_moment_regular_on_native_phase_product ψ w μ hμ s hF' hmul p.1 p.2
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  have hQA : IsLocalDiffeomorph IE IE ∞ q := actual_cover_adapted_local_diffeomorph IP q hq
  have hFA : IsLocalDiffeomorph IE IE ∞ F := fun p=>(hQA p).comp IE M (hj (q p))
  obtain ⟨_,_,_,_,hHam,_⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O s q hq hPhase
  refine ⟨hHam,fun p=>?_⟩
  have hR : Surjective (actualNativePhaseMomentJet (E:=ES) f p) :=
    (actual_native_finite_cover_moment_regular_iff F hFA μ hμ.smooth p).2 (hRank p)
  exact ⟨actual_native_phase_reduced_tangent_form_alternating Ψ wUp f hHam p,
    fun u hu=>actual_native_phase_reduced_tangent_form_nondegenerate Ψ wUp f hHam p hR u hu⟩

#print axioms actual_signed_phase_cover_reduced_tangent_alternating_nd
end CannasHarness.Smooth.Ch30ActualPhaseTangentReduction

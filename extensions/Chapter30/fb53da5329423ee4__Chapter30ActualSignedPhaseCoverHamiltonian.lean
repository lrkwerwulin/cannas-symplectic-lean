import CannasHarness.Chapter30ActualOriginalPhaseMomentFactor
import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure

/-! The exact original phase projection is equivariant for the
genuine free native upstairs action. Its same signed pullback form
and literal original moment pullback then satisfy the native
Hamiltonian equation. No moment or symplectic law upstairs supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3150000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualFreePhaseReduction
open Ch30ActualCoverLiouville Ch30FiniteCoverVolume

variable {n : ℕ} {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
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

private theorem eqSymplecticOfFormEq {E N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    (u v : SymplecticForm E N) (h : u.form=v.form) : u=v := by
  cases u
  cases v
  cases h
  rfl

/-- Exact full native signed Hamiltonian data with the lifted moment
literally equal to the original slice moment on the second coordinate. -/
theorem actual_signed_phase_cover_free_hamiltonian
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O)
    (hq : IsLocalDiffeomorph IP IE ∞ q)
    (hPhase : (Subtype.val : O→M) ∘ q=fun t : G×X=>ψ.action t.1 (s t.2)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq
      (actual_dh_original_open_symplectic (n:=n) w O)
    let F := (Subtype.val : O→M) ∘ q
    Ψ.IsFree ∧ (∀ a p,F (Ψ.action a p)=ψ.action a (F p)) ∧
      wUp.form=Form.pullback (E:=ES) (F:=ES) F w.form ∧
      Ψ.IsSymplectic wUp ∧ IsMomentMap Ψ wUp (μ∘F) ∧
      μ∘F=(μ∘s)∘(Prod.snd : G×X→X) := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq
    (actual_dh_original_open_symplectic (n:=n) w O)
  let j : O→M := Subtype.val
  let F := j∘q
  change Ψ.IsFree ∧ (∀ a p,F (Ψ.action a p)=ψ.action a (F p)) ∧
    wUp.form=Form.pullback (E:=ES) (F:=ES) F w.form ∧
    Ψ.IsSymplectic wUp ∧ IsMomentMap Ψ wUp (μ∘F) ∧
    μ∘F=(μ∘s)∘(Prod.snd : G×X→X)
  have hQ₁ : IsLocalDiffeomorph IE IE ∞ q := actual_cover_adapted_local_diffeomorph IP q hq
  have hj : IsLocalDiffeomorph IE IE ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IE IE ∞ F := fun p=>(hQ₁ p).comp IE M (hj (q p))
  have hEq (a : G) (p : G×X) : F (Ψ.action a p)=ψ.action a (F p) :=
    actual_original_phase_projection_equivariant ψ s F hPhase a p
  have hForm : wUp.form=Form.pullback (E:=ES) (F:=ES) F w.form :=
    (actual_native_cover_form_pullback_comp q j hQ₁.contMDiff hj.contMDiff w.form).symm
  have hx : wUp=actualNativeLocalDiffPullbackSymplectic F hF w :=
    eqSymplecticOfFormEq _ _ hForm
  have hHam := actual_native_symplectic_cover_lifts_original_hamiltonian Ψ ψ F hF hEq w hω μ hμ
  refine ⟨actual_phase_cover_smooth_action_free hmul q hq,hEq,hForm,?_,?_,?_⟩
  · exact hx.symm ▸ hHam.1
  · exact hx.symm ▸ hHam.2
  · exact actual_original_phase_moment_factors ψ w μ hμ s F hPhase

#print axioms actual_signed_phase_cover_free_hamiltonian
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction

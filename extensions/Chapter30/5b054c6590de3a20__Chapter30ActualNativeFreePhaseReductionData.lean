import CannasHarness.Chapter30ActualSignedPhaseCoverHamiltonian
import CannasHarness.Chapter30ActualPhaseLevelOrbitQuotient
import CannasHarness.Chapter30ActualPhaseSliceMomentSubmersion

/-! Assemble genuinely native free phase Hamiltonian data, actual
slice rank and the literal level orbit quotient in one reusable interface.
This concerns the fixed same phase projection and signed pullback. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
noncomputable section
open Function Set Topology TopologicalSpace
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
local notation "Iμ" => 𝓘(ℝ,TD)

def ActualNativeFreePhaseReductionData
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (μ : M→TD)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IE ∞ q) : Prop :=
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IE ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let F := (Subtype.val : O→M)∘q
  let f := μ∘F
  let m := μ∘s
  Ψ.IsFree ∧ (∀ a x,F (Ψ.action a x)=ψ.action a (F x)) ∧
    wUp.form=Form.pullback (E:=ES) (F:=ES) F w.form ∧ Ψ.IsSymplectic wUp ∧
    IsMomentMap Ψ wUp f ∧ ContMDiff IB Iμ ∞ m ∧
    (∀ x : X,Surjective (mfderiv IB Iμ m x : B→L[ℝ]TD)) ∧
    ∃ hFact : f=m∘(Prod.snd : G×X→X),
      ∀ c : TD,Nonempty (ActualPhaseLevelOrbitQuotient f m hFact c ≃ₜ ActualSliceMomentLevel m c)

variable [FiniteDimensional ℝ D]

theorem actual_native_free_phase_reduction_data
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) :
    ActualNativeFreePhaseReductionData (n:=n) ψ w μ hmul O s q hq := by
  let j : O→M := Subtype.val
  let F := j∘q
  have hj : IsLocalDiffeomorph IE IE ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : IsLocalDiffeomorph IP IE ∞ F := fun y=>(hq y).comp IE M (hj (q y))
  obtain ⟨hFree,hEq,hForm,hPres,hHam,hFact⟩ :=
    actual_signed_phase_cover_free_hamiltonian (n:=n) ψ w hω μ hμ hmul O s q hq hPhase
  obtain ⟨hSmooth,hRank⟩ :=
    actual_native_phase_slice_moment_submersion ψ w μ hμ hmul s F hF hPhase
  refine ⟨hFree,hEq,hForm,hPres,hHam,hSmooth,hRank,hFact,?_⟩
  exact fun c=>⟨actualPhaseLevelOrbitQuotientHomeomorph (μ∘F) (μ∘s) hFact c⟩

#print axioms actual_native_free_phase_reduction_data
end CannasHarness.Smooth.Ch30ActualFreePhaseReduction

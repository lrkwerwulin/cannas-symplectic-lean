import CannasHarness.Chapter30ActualSmoothPhaseLevelAtlasTangentComparison
import CannasHarness.Chapter30ActualNativeFreePhaseReductionData

/-! Original signed phase-cover specialization: genuine smooth slice level and actual tangent-quotient comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3550000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceLevelAtlas
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualPhaseTangentReduction
open Ch30FiniteCoverVolume

variable {G D B X : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "TD" => (D→L[ℝ]ℝ)
local notation "Iμ" => 𝓘(ℝ,TD)
local notation "K" => ActualStandardLevelCoordinates B TD
local notation "IK" => 𝓘(ℝ,K)

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)

/-- Native smooth inherited level and quotient tangent comparison
for the actual original signed phase cover, with no additional
slice-manifold or tangent-quotient witness. -/
theorem actual_original_signed_phase_smooth_level_and_tangent_comparison
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M) (hω : ψ.IsSymplectic w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ)
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2)) (c : TD) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    let f := μ∘(Subtype.val : O→M)∘q
    let m := μ∘s
    ∃ (hHam : IsMomentMap Ψ wUp f)
      (A : ChartedSpace K (ActualNativeFixedLevel m c)),
      letI := A
      IsManifold IK ∞ (ActualNativeFixedLevel m c) ∧
      ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X) ∧
      ∀ x : ActualNativeFixedLevel m c,
        let p : G×X := ((1:G),x.val)
        ∃ e : ActualNativePhaseReducedTangent Ψ wUp f hHam p ≃ₗ[ℝ] K,
          ∀ u : actualNativePhaseLevelJetModule (E:=ES) f p,
            (mfderiv IK IB (Subtype.val : ActualNativeFixedLevel m c→X) x : K→L[ℝ]B)
                (e (Submodule.Quotient.mk u)) =
              (mfderiv IS IB (Prod.snd : G×X→X) p : ES→L[ℝ]B) u.val := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let f := μ∘(Subtype.val : O→M)∘q
  let m := μ∘s
  have hD := actual_native_free_phase_reduction_data (n:=n) ψ w hω μ hμ hmul O s q hq hPhase
  obtain ⟨_,_,_,_,hHam,hm,hRank,hFact,_⟩ := hD
  let hR (x : ActualNativeFixedLevel m c) := hRank x.val
  let hDim := actual_native_fixed_level_standard_finrank m c hR
  let A := actualNativeFixedLevelChartedSpace m hm c hR hDim
  letI := A
  obtain ⟨hM,hI,hT⟩ := actual_adapted_phase_level_tangent_comparison
    hmul q hq f m hm hFact c hR wUp
  exact ⟨hHam,A,hM,hI,hT hHam⟩

#print axioms actual_original_signed_phase_smooth_level_and_tangent_comparison
end CannasHarness.Smooth.Ch30ActualSliceLevelAtlas

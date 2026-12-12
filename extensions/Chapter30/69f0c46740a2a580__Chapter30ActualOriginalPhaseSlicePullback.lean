import CannasHarness.Chapter30ActualPhaseFixedLevelUnitSection
import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure

/-! Signed calibration: the actual unit-section pullback is exactly
the original ambient symplectic form restricted along the literal
slice-level inclusion. No scalar or orientation convention is changed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
noncomputable section
open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualSliceLevelAtlas Ch30FiniteCoverVolume

variable {G D B K X M Y : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)

theorem actual_original_phase_slice_unit_pullback_eq
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M)
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2))
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    Form.pullback (E:=K) (actualFixedLevelUnit (G:=G) m c) wUp.form =
      Form.pullback (E:=K) (s∘(Subtype.val : ActualNativeFixedLevel m c→X)) w.form := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let a := actualFixedLevelUnit (G:=G) m c
  let j : O→M := Subtype.val
  let F := j∘q
  let i : ActualNativeFixedLevel m c→X := Subtype.val
  have hqA : IsLocalDiffeomorph IS IS ∞ q := actual_cover_adapted_local_diffeomorph IP q hq
  have hJ : IsLocalDiffeomorph IS IS ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : ContMDiff IS IS ∞ F := hJ.contMDiff.comp hqA.contMDiff
  have ha := actual_fixed_level_unit_smooth m c hi q hq
  have hW : wUp.form=Form.pullback (E:=ES) (F:=ES) F w.form :=
    (actual_native_cover_form_pullback_comp q j hqA.contMDiff hJ.contMDiff w.form).symm
  have hA : F∘a=s∘i := by
    funext x
    exact (congrFun hPhase (a x)).trans (ψ.one (s x.val))
  exact (congrArg (fun B : Form ES (G×X) 2=>Form.pullback (E:=K) a B) hW).trans
    ((actual_native_cover_form_pullback_comp a F ha hF w.form).symm.trans
      (congrArg (fun y : ActualNativeFixedLevel m c→M=>Form.pullback (E:=K) y w.form) hA))

#print axioms actual_original_phase_slice_unit_pullback_eq
end CannasHarness.Smooth.Ch30ActualSliceReducedForm

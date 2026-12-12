import CannasHarness.Chapter30ActualLiteralPhaseProductLevel
import CannasHarness.Chapter30ActualOriginalOpenCoverMeasure

/-! Exact calibration from original ambient form to the signed
phase cover on the whole product level. The map is literally
(g,x) ↦ g · s(x), not a different choice of orbit chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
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

theorem actual_original_phase_product_level_signed_cover_pullback
    (ψ : SmoothAction D G ES M) (w : SymplecticForm ES M)
    (O : Opens M) (s : X→M) (q : G×X→O) (hq : IsLocalDiffeomorph IP IS ∞ q)
    (hPhase : (Subtype.val : O→M)∘q=fun t : G×X=>ψ.action t.1 (s t.2))
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X)) :
    letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
    let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
    Form.pullback (E:=D×K) (fun t : G×ActualNativeFixedLevel m c=>ψ.action t.1 (s t.2.val)) w.form =
      Form.pullback (E:=D×K) (actualPhaseProductLevelInclusion (G:=G) m c) wUp.form := by
  letI := actualCoverAdaptedChartedSpace (E:=ES) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  letI : IsManifold IS ∞ (G×X) := actual_cover_adapted_isManifold IP q hq
  let wUp := actualCoverAdaptedSignedPullback (n:=n) IP q hq (actual_dh_original_open_symplectic (n:=n) w O)
  let j : O→M := Subtype.val
  let F := j∘q
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  have hqA : IsLocalDiffeomorph IS IS ∞ q := actual_cover_adapted_local_diffeomorph IP q hq
  have hJ : IsLocalDiffeomorph IS IS ∞ j := actual_dh_open_inclusion_local_diff O
  have hF : ContMDiff IS IS ∞ F := hJ.contMDiff.comp hqA.contMDiff
  have ha := actual_product_level_inclusion_smooth m c hi q hq
  have hW : Form.pullback (E:=ES) (F:=ES) F w.form=wUp.form :=
    actual_native_cover_form_pullback_comp q j hqA.contMDiff hJ.contMDiff w.form
  have hP : (fun t : G×ActualNativeFixedLevel m c=>ψ.action t.1 (s t.2.val))=F∘a :=
    funext fun t=>(congrFun hPhase (a t)).symm
  exact (congrArg (fun y : G×ActualNativeFixedLevel m c→M=>Form.pullback (E:=D×K) y w.form) hP).trans
    ((actual_native_cover_form_pullback_comp a F ha hF w.form).trans
      (congrArg (fun η : Form ES (G×X) 2=>Form.pullback (E:=D×K) a η) hW))

#print axioms actual_original_phase_product_level_signed_cover_pullback
end CannasHarness.Smooth.Ch30ActualProductLevelForm

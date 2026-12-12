import CannasHarness.Chapter30ActualPhaseProductLevelCoordinateJets
import CannasHarness.Chapter30ActualNativeOrbitTranslation
import CannasHarness.Chapter30ActualNativePhaseLevelJetRadical

/-! At every group point of the genuine level product, the first
coordinate jet is an actual infinitesimal orbit jet, by a genuine
translation derivative. The second coordinate jet is the actual
action derivative applied to the smooth unit-section jet. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualProductLevelForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas
open Ch30ActualSliceReducedForm Ch30ActualPhaseTangentReduction Ch30ActualNativeOrbitWindow

variable {G D B K X E N Y : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "ID" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod ID IB
local notation "IT" => 𝓘(ℝ,D×K)
local notation "IE" => 𝓘(ℝ,E)

theorem actual_phase_product_level_vertical_is_orbit
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (g : G) (x : ActualNativeFixedLevel m c) (v : D) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let a := actualPhaseProductLevelInclusion (G:=G) m c
    ∃ u : D,actualNativePhaseOrbitJet Ψ (a (g,x)) u=
      (mfderiv IT IE a (g,x) : (D×K)→L[ℝ]E) (v,0) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  let b : G→G×X := fun t=>a (t,x)
  let R := actualNativeGroupLeftTranslation g hmul
  let C : D≃L[ℝ]D := R.mfderivToContinuousLinearEquiv (by simp) (1:G)
  let P : D→L[ℝ]E := mfderiv ID IE b g
  have hB₀ : ContMDiff ID IT ∞ (fun t : G=>(t,x)) := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hB : ContMDiff ID IE ∞ b :=
    (actual_product_level_inclusion_smooth m c hi q hq).comp hB₀
  have h1 : R (1:G)=g := mul_one g
  have hEq : (fun t : G=>Ψ.action t (a (g,x)))=b∘(R:G→G) := by
    funext t
    exact Prod.ext (mul_comm t g) rfl
  have hb₀ : HasMFDerivAt ID IE b g P := (hB.mdifferentiableAt (by simp)).hasMFDerivAt
  have hb : HasMFDerivAt ID IE b (R (1:G)) P := h1.symm ▸ hb₀
  have hc : HasMFDerivAt ID ID (R:G→G) (1:G) C.toContinuousLinearMap :=
    (R.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : (mfderiv ID IE (b∘(R:G→G)) (1:G) : D→L[ℝ]E)=P.comp C.toContinuousLinearMap :=
    (hb.comp (1:G) hc).mfderiv
  have h0 : actualNativePhaseOrbitJet Ψ (a (g,x)) =
      (mfderiv ID IE (b∘(R:G→G)) (1:G) : D→L[ℝ]E) := by
    change (mfderiv ID IE (fun t : G=>Ψ.action t (a (g,x))) (1:G) : D→L[ℝ]E) =
      (mfderiv ID IE (b∘(R:G→G)) (1:G) : D→L[ℝ]E)
    rw [hEq]
  obtain ⟨u,hu⟩ := C.surjective v
  refine ⟨u,?_⟩
  exact (DFunLike.congr_fun (h0.trans hD) u).trans ((congrArg P hu).trans
    ((actual_phase_product_level_inclusion_coordinate_jets q hq m c hi g x).1 v).symm)


theorem actual_phase_product_level_horizontal_is_anchor_translate
    (hmul : ContMDiff ((ID).prod (ID)) ID ∞ (fun t : G×G=>t.1*t.2))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q)
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (g : G) (x : ActualNativeFixedLevel m c) (v : K) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
    let Ψ := actualPhaseCoverSmoothAction hmul q hq
    let a := actualPhaseProductLevelInclusion (G:=G) m c
    let σ := actualFixedLevelUnit (G:=G) m c
    (mfderiv IT IE a (g,x) : (D×K)→L[ℝ]E) (0,v)=
      (mfderiv IE IE (Ψ.action g) (σ x) : E→L[ℝ]E) ((mfderiv IK IE σ x : K→L[ℝ]E) v) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  letI := actualPhaseLevelProductCharts (D:=D) (K:=K) (G:=G) m c
  let Ψ := actualPhaseCoverSmoothAction hmul q hq
  let a := actualPhaseProductLevelInclusion (G:=G) m c
  let σ := actualFixedLevelUnit (G:=G) m c
  have hσ := actual_fixed_level_unit_smooth m c hi q hq
  have hAct : ContMDiff IE IE ∞ (Ψ.action g) := Ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : (fun y : ActualNativeFixedLevel m c=>a (g,y))=(Ψ.action g)∘σ := by
    funext y
    exact Prod.ext (mul_one g).symm rfl
  have h := (actual_phase_product_level_inclusion_coordinate_jets q hq m c hi g x).2 v
  rw [he,mfderiv_comp x (hAct.mdifferentiableAt (by simp)) (hσ.mdifferentiableAt (by simp))] at h
  exact h

#print axioms actual_phase_product_level_vertical_is_orbit
#print axioms actual_phase_product_level_horizontal_is_anchor_translate
end CannasHarness.Smooth.Ch30ActualProductLevelForm

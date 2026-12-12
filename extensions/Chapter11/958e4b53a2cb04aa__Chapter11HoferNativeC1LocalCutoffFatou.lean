import CannasHarness.Chapter11HoferNativeC1TargetCutoffPullback

/-! Genuine cutoff pullback limits and lower semicontinuity on a
single fixed measurable part of the actual open window. The
cutoff is held constant across the actual sequence during Fatou. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble Ch16LocalExteriorCalculus Ch06AlternatingPullbackSmooth
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
local notation "L" => P→L[ℝ]W
local notation "B" => W [⋀^Fin 2]→L[ℝ]ℝ
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

private def cutoffPairProbe (p : B×L) : ℝ := (p.1.compContinuousLinearMap p.2) ![domainS,domainT]

private theorem cutoffPairProbe_continuous : Continuous cutoffPairProbe :=
  (ContinuousAlternatingMap.apply ℝ P ℝ ![domainS,domainT]).continuous.comp
    ((tensor_pullback_smooth (D:=P) (E:=W) 2).continuous)

omit [IsManifold IE ∞ M] in
private theorem c1_cutoff_eq_probe
    (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ) (g : P→W) (c : AdmissibleHoferCutoff) (z : P) :
    nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z=
    cutoffPairProbe (Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c) (g z),
      fderiv ℝ g z) := by
  unfold nativeHoferC1TargetPullbackDensity Form.eval₂ Form.pullback cutoffPairProbe
  rw [mfderiv_eq_fderiv]
  rfl

theorem native_hofer_C1_cutoff_density_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) {U : Set P} (hU : IsOpen U) (hg : ContDiffOn ℝ 1 g U) (hIm : MapsTo g U T)
    (c : AdmissibleHoferCutoff) :
    ContinuousOn (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c) U := by
  have hB := (native_hofer_C1_target_cutoff_exterior_continuousOn α hα u₀ a₀ hT hu₀ ha₀ c).comp hg.continuousOn hIm
  have hL := hg.continuousOn_fderiv_of_isOpen hU (by rfl)
  exact (cutoffPairProbe_continuous.comp_continuousOn (hB.prodMk hL)).congr
    (fun z _=>c1_cutoff_eq_probe α u₀ a₀ g c z)

theorem native_hofer_C1_cutoff_density_converges_at_same_chart_jet
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (gₙ : ℕ→P→W) (g : P→W) (z : P) (hz : g z∈T)
    (hZ : Tendsto (fun n=>gₙ n z) atTop (𝓝 (g z)))
    (hD : Tendsto (fun n=>fderiv ℝ (gₙ n) z) atTop (𝓝 (fderiv ℝ g z)))
    (c : AdmissibleHoferCutoff) :
    Tendsto (fun n=>nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) c z) atTop
      (𝓝 (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z)) := by
  have hC := (native_hofer_C1_target_cutoff_exterior_continuousOn α hα u₀ a₀ hT hu₀ ha₀ c
    (g z) hz).continuousAt (hT.mem_nhds hz)
  let A := fun y=>(show B from Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c) y)
  have h : Tendsto (fun n=>cutoffPairProbe (A (gₙ n z),fderiv ℝ (gₙ n) z)) atTop
      (𝓝 (cutoffPairProbe (A (g z),fderiv ℝ g z))) :=
    cutoffPairProbe_continuous.continuousAt.tendsto.comp ((hC.tendsto.comp hZ).prodMk_nhds hD)
  simpa only [c1_cutoff_eq_probe,A] using h


theorem actual_native_hofer_C1_fixed_domain_energy_liminf
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (gₙ : ℕ→P→W) (g : P→W) {U A : Set P} (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A⊆U)
    (hF : ∀ n,ContDiffOn ℝ 1 (gₙ n) U) (hIm : ∀ n,MapsTo (gₙ n) U T) (hG : MapsTo g U T)
    (hZ : ∀ z∈U,Tendsto (fun n=>gₙ n z) atTop (𝓝 (g z)))
    (hD : ∀ z∈U,Tendsto (fun n=>fderiv ℝ (gₙ n) z) atTop (𝓝 (fderiv ℝ g z))) :
    nativeHoferC1TargetPullbackEnergy α u₀ a₀ g A≤
      liminf (fun n=>nativeHoferC1TargetPullbackEnergy α u₀ a₀ (gₙ n) A) atTop := by
  classical
  apply iSup_le
  intro c
  let F := fun n=>A.indicator (fun z=>ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) c z))
  let G := A.indicator (fun z=>ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z))
  have hMeas (n : ℕ) : Measurable (F n) := by
    change Measurable (A.piecewise (fun z=>ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀
      (gₙ n) c z)) (fun _=>0))
    have hBase : ContinuousOn (fun z=>ENNReal.ofReal
        (nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) c z)) A :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((native_hofer_C1_cutoff_density_continuousOn α hα u₀ a₀ hT hu₀ ha₀ (gₙ n) hU (hF n) (hIm n) c).mono hAU)
    exact hBase.measurable_piecewise continuous_const.continuousOn hA
  have hLim (z : P) : Tendsto (fun n=>F n z) atTop (𝓝 (G z)) := by
    by_cases hz : z∈A
    · simpa only [F,G,indicator_of_mem hz] using ENNReal.tendsto_ofReal
        (native_hofer_C1_cutoff_density_converges_at_same_chart_jet α hα u₀ a₀ hT hu₀ ha₀ gₙ g z
          (hG (hAU hz)) (hZ z (hAU hz)) (hD z (hAU hz)) c)
    · simpa only [F,G,indicator_of_notMem hz] using (tendsto_const_nhds (x:=(0:ℝ≥0∞)))
  have hMass (n : ℕ) : (∫⁻ z,F n z ∂volume)≤nativeHoferC1TargetPullbackEnergy α u₀ a₀ (gₙ n) A := by
    unfold F
    rw [lintegral_indicator hA]
    exact le_iSup (fun d : AdmissibleHoferCutoff=>∫⁻ z in A,
      ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) d z) ∂volume) c
  change (∫⁻ z in A,ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) ∂volume)≤_
  rw [←lintegral_indicator hA]
  change (∫⁻ z,G z ∂volume)≤_
  calc
    _=∫⁻ z,liminf (fun n=>F n z) atTop ∂volume := lintegral_congr (fun z=>(hLim z).liminf_eq.symm)
    _≤liminf (fun n=>∫⁻ z,F n z ∂volume) atTop := lintegral_liminf_le hMeas
    _≤_ := liminf_le_liminf (Eventually.of_forall hMass)

#print axioms native_hofer_C1_cutoff_density_continuousOn
#print axioms native_hofer_C1_cutoff_density_converges_at_same_chart_jet
#print axioms actual_native_hofer_C1_fixed_domain_energy_liminf
end CannasHarness.Smooth.Ch11HoferNativeBoundary

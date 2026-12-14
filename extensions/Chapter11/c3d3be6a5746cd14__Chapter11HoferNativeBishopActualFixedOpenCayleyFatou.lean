import CannasHarness.Chapter11HoferNativeBishopSameHalfCayleyNativeJets
import CannasHarness.Chapter11HoferNativeBishopWholePlaneTrueCutoffFatou

/-! Fatou on the same fixed real open source domain. Actual native
jets are needed only there; the indicator outside is literal zero
and makes no analytic claim at the seam. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1050000
noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary Ch16LocalExteriorCalculus
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem native_bishop_actual_cutoff_jet_limit_at_one_point
    (α : Form E M 1) (hα : α.IsSmooth)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (c : AdmissibleHoferCutoff) (z : P)
    (hA : Tendsto (fun n=>aₙ n z) atTop (𝓝 (a z)))
    (hD : ∀ e : P,
      Tendsto (fun n=>fderiv ℝ (aₙ n) z e) atTop (𝓝 (fderiv ℝ a z e)) ∧
      Tendsto (fun n=>nativeBubbleDirection (E:=E) (uₙ n) z e)
        atTop (𝓝 (nativeBubbleDirection (E:=E) u z e))) :
    Tendsto (fun n=>nativeBubbleCutoffJet α (uₙ n) (aₙ n) c z) atTop
      (𝓝 (nativeBubbleCutoffJet α u a c z)) := by
  have hαv (e : P) : Tendsto (fun n=>Form.eval₁ α (uₙ n z) (mfderiv IP IE (uₙ n) z e))
      atTop (𝓝 (Form.eval₁ α (u z) (mfderiv IP IE u z e))) :=
    (native_horizontal_covector_value_continuous α hα).continuousAt.tendsto.comp (hD e).2
  have h₂ := native_bubble_two_form_tangent_limit _ (exteriorDerivative_isSmooth α hα)
    (fun n=>uₙ n z) (fun n=>mfderiv IP IE (uₙ n) z domainS)
    (fun n=>mfderiv IP IE (uₙ n) z domainT) (u z)
    (mfderiv IP IE u z domainS) (mfderiv IP IE u z domainT)
    (hD domainS).2 (hD domainT).2
  have hφ := c.smooth.continuous.continuousAt.tendsto.comp hA
  have hφd := (c.smooth.continuous_deriv (by simp)).continuousAt.tendsto.comp hA
  exact (hφd.mul ((((hD domainS).1).mul (hαv domainT)).sub (((hD domainT).1).mul (hαv domainS)))).add
    (hφ.mul h₂)

theorem native_bishop_actual_fixed_open_hofer_energy_liminf
    (α : Form E M 1) (hα : α.IsSmooth) {U : Set P} (hU : IsOpen U)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {u : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) U) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) U)
    (hu : ContMDiffOn IP IE ∞ u U) (ha : ContDiffOn ℝ ∞ a U)
    (hJ : ∀ z∈U,Tendsto (fun n=>aₙ n z) atTop (𝓝 (a z)) ∧ ∀ e : P,
      Tendsto (fun n=>fderiv ℝ (aₙ n) z e) atTop (𝓝 (fderiv ℝ a z e)) ∧
      Tendsto (fun n=>nativeBubbleDirection (E:=E) (uₙ n) z e)
        atTop (𝓝 (nativeBubbleDirection (E:=E) u z e))) :
    actualOpenDomainHoferEnergy α u a U≤liminf (fun n=>actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) U) atTop := by
  classical
  apply iSup_le
  intro c
  let D := fun n=>actualHoferDensity α (uₙ n) (aₙ n) c.toFun
  let F := fun n=>U.indicator (fun z=>ENNReal.ofReal (D n z))
  let G := U.indicator (fun z=>ENNReal.ofReal (actualHoferDensity α u a c.toFun z))
  have hC (n : ℕ) : ContinuousOn (D n) U := by
    intro z hz
    exact (actual_hofer_density_continuousAt α hα (uₙ n) hU (huₙ n) (aₙ n) c.toFun z hz
      ((haₙ n z hz).contDiffAt (hU.mem_nhds hz)) c.smooth.contDiffAt).continuousWithinAt
  have hMeas (n : ℕ) : Measurable (F n) := by
    change Measurable (U.piecewise (fun z=>ENNReal.ofReal (D n z)) (fun _=>0))
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hC n)).measurable_piecewise
      continuous_const.continuousOn hU.measurableSet
  have hLim (z : P) : Tendsto (fun n=>F n z) atTop (𝓝 (G z)) := by
    by_cases hz : z∈U
    · have h := ENNReal.tendsto_ofReal
        (native_bishop_actual_cutoff_jet_limit_at_one_point α hα c z (hJ z hz).1 (hJ z hz).2)
      have eG : G z=ENNReal.ofReal (nativeBubbleCutoffJet α u a c z) := by
        change U.indicator _ z=_
        rw [indicator_of_mem hz,native_bubble_cutoff_jet_is_actual α hα u a hU hu ha c z hz]
      rw [eG]
      apply h.congr'
      exact Eventually.of_forall fun n=>by
        change ENNReal.ofReal (nativeBubbleCutoffJet α (uₙ n) (aₙ n) c z)=U.indicator _ z
        rw [indicator_of_mem hz]
        exact congrArg ENNReal.ofReal (native_bubble_cutoff_jet_is_actual α hα (uₙ n) (aₙ n)
          hU (huₙ n) (haₙ n) c z hz).symm
    · simpa only [F,G,indicator_of_notMem hz] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(0:ℝ≥0∞)) atTop (𝓝 0))
  have hMass (n : ℕ) : (∫⁻ z,F n z ∂volume)≤actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) U := by
    change (∫⁻ z,U.indicator (fun x=>ENNReal.ofReal (D n x)) z ∂volume)≤_
    rw [lintegral_indicator hU.measurableSet]
    exact le_iSup (fun f : AdmissibleHoferCutoff=>∫⁻ z in U,
      ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) f.toFun z) ∂volume) c
  change (∫⁻ z in U,ENNReal.ofReal (actualHoferDensity α u a c.toFun z) ∂volume)≤_
  calc
    _=∫⁻ z,G z ∂volume := (lintegral_indicator hU.measurableSet _).symm
    _=∫⁻ z,liminf (fun n=>F n z) atTop ∂volume := lintegral_congr (fun z=>(hLim z).liminf_eq.symm)
    _≤liminf (fun n=>∫⁻ z,F n z ∂volume) atTop := lintegral_liminf_le hMeas
    _≤_ := liminf_le_liminf (Eventually.of_forall hMass)

theorem native_bishop_actual_hofer_energy_height_congr_open
    (α : Form E M 1) (hα : α.IsSmooth) {U : Set P} (hU : IsOpen U)
    (u : P→M) (hu : ContMDiffOn IP IE ∞ u U) (a b : P→ℝ)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (he : EqOn a b U) :
    actualOpenDomainHoferEnergy α u a U=actualOpenDomainHoferEnergy α u b U := by
  unfold actualOpenDomainHoferEnergy
  apply iSup_congr
  intro c
  apply setLIntegral_congr_fun hU.measurableSet
  intro z hz
  have hzD : a=ᶠ[𝓝 z] b := by
    filter_upwards [hU.mem_nhds hz] with x hx
    exact he hx
  change ENNReal.ofReal (actualHoferDensity α u a c.toFun z)=
    ENNReal.ofReal (actualHoferDensity α u b c.toFun z)
  rw [native_bubble_cutoff_jet_is_actual α hα u a hU hu ha c z hz,
    native_bubble_cutoff_jet_is_actual α hα u b hU hu hb c z hz]
  simp only [nativeBubbleCutoffJet,he hz,hzD.fderiv_eq]

#print axioms native_bishop_actual_cutoff_jet_limit_at_one_point
#print axioms native_bishop_actual_fixed_open_hofer_energy_liminf
#print axioms native_bishop_actual_hofer_energy_height_congr_open
end CannasHarness.Smooth.Ch11HoferNativeBubble


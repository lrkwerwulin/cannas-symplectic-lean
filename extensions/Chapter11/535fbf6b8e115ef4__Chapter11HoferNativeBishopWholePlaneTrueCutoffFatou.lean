import CannasHarness.Chapter11HoferNativeBishopFullObservedNativeFirstJets
import CannasHarness.Chapter11HoferNativeBubbleEnergyLiminf

/-! The original smooth cutoff densities converge to the genuine
first-order signed cutoff density of the original C1 limit. For
each fixed admissible cutoff separately, Fatou sees the actual
exhausting original domains and the original energy bound.
No exterior derivative of a merely continuous pullback is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Function Manifold Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)

theorem native_bishop_C1_original_cutoff_jet_signed_identity
    (α : Form E M 1) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E) (v : P→M) (a : P→ℝ)
    (c : AdmissibleHoferCutoff) (z : P) (hCR : CylindricalCRAt α X (J (v z)) v a z) :
    let w := reebProjection α X (v z) (mfderiv IP IE v z domainS)
    nativeBubbleCutoffJet α v a c z=
      deriv c.toFun (a z)*((fderiv ℝ a z domainS)^2+(fderiv ℝ a z domainT)^2)+
        c.toFun (a z)*Form.eval₂ (Form.exteriorDerivative α) (v z) w (J (v z) w) := by
  intro w
  have hS : Form.eval₁ α (v z) (mfderiv IP IE v z domainS)= -fderiv ℝ a z domainT := by
    rw [hCR.real_t,neg_neg]
  unfold nativeBubbleCutoffJet
  rw [←hCR.real_s,hS,exterior_eq_on_reeb_projected_pair α X hX (v z),hCR.horizontal_t]
  change deriv c.toFun (a z)*(_-_) + c.toFun (a z)*_ = _
  ring

theorem native_bishop_C1_original_cutoff_jet_nonnegative
    (α : Form E M 1) (X : SmoothVectorField E M) (hX : IsReebVectorField α X)
    (J : M→E→L[ℝ]E)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (v : P→M) (a : P→ℝ) (c : AdmissibleHoferCutoff) (z : P)
    (hCR : CylindricalCRAt α X (J (v z)) v a z) :
    0≤nativeBubbleCutoffJet α v a c z := by
  rw [native_bishop_C1_original_cutoff_jet_signed_identity α X hX J v a c z hCR]
  exact add_nonneg (mul_nonneg (c.deriv_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (c.lower _) (hPos _ _ (reebProjection_in_contact_plane α X hX _ _)))

theorem native_bishop_C1_true_original_cutoff_fatou
    (α : Form E M 1) (hα : α.IsSmooth)
    {U : ℕ→Set P} (hU : ∀ n,IsOpen (U n)) (hEx : ∀ z : P,∀ᶠ n in atTop,z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {v : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ v a)
    (c : AdmissibleHoferCutoff) :
    let F := fun n=>(U n).indicator (fun z=>ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) c.toFun z))
    (∀ z,Tendsto (fun n=>F n z) atTop (𝓝 (ENNReal.ofReal (nativeBubbleCutoffJet α v a c z)))) ∧
    (∫⁻ z,ENNReal.ofReal (nativeBubbleCutoffJet α v a c z) ∂volume)≤
      liminf (fun n=>∫⁻ z in U n,ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) c.toFun z) ∂volume) atTop := by
  classical
  intro F
  let D := fun n=>actualHoferDensity α (uₙ n) (aₙ n) c.toFun
  have hC (n : ℕ) : ContinuousOn (D n) (U n) := by
    intro z hz
    exact (actual_hofer_density_continuousAt α hα (uₙ n) (hU n) (huₙ n) (aₙ n) c.toFun z hz
      ((haₙ n z hz).contDiffAt ((hU n).mem_nhds hz)) c.smooth.contDiffAt).continuousWithinAt
  have hMeas (n : ℕ) : Measurable (F n) := by
    change Measurable ((U n).piecewise (fun z=>ENNReal.ofReal (D n z)) (fun _=>0))
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hC n)).measurable_piecewise
      continuous_const.continuousOn (hU n).measurableSet
  have hLim (z : P) : Tendsto (fun n=>F n z) atTop (𝓝 (ENNReal.ofReal (nativeBubbleCutoffJet α v a c z))) := by
    apply (ENNReal.tendsto_ofReal (native_bubble_cutoff_jet_tendsto α hα hJ c z)).congr'
    filter_upwards [hEx z] with n hn
    change ENNReal.ofReal (nativeBubbleCutoffJet α (uₙ n) (aₙ n) c z)=
      (U n).indicator (fun y=>ENNReal.ofReal (D n y)) z
    rw [indicator_of_mem hn]
    exact congrArg ENNReal.ofReal (native_bubble_cutoff_jet_is_actual α hα (uₙ n) (aₙ n)
      (hU n) (huₙ n) (haₙ n) c z hn).symm
  have hMass (n : ℕ) : (∫⁻ z,F n z ∂volume)=∫⁻ z in U n,ENNReal.ofReal (D n z) ∂volume := by
    change (∫⁻ z,(U n).indicator (fun q=>ENNReal.ofReal (D n q)) z ∂volume)=_
    exact lintegral_indicator (hU n).measurableSet (fun z=>ENNReal.ofReal (D n z))
  refine ⟨hLim,?_⟩
  calc
    _=∫⁻ z,liminf (fun n=>F n z) atTop ∂volume :=
      lintegral_congr (fun z=>(hLim z).liminf_eq.symm)
    _≤liminf (fun n=>∫⁻ z,F n z ∂volume) atTop := lintegral_liminf_le hMeas
    _=_ := congrArg (fun L : ℕ→ℝ≥0∞=>liminf L atTop) (funext hMass)

theorem native_bishop_C1_true_original_cutoff_bound
    (α : Form E M 1) (hα : α.IsSmooth)
    {U : ℕ→Set P} (hU : ∀ n,IsOpen (U n)) (hEx : ∀ z : P,∀ᶠ n in atTop,z∈U n)
    {uₙ : ℕ→P→M} {aₙ : ℕ→P→ℝ} {v : P→M} {a : P→ℝ}
    (huₙ : ∀ n,ContMDiffOn IP IE ∞ (uₙ n) (U n)) (haₙ : ∀ n,ContDiffOn ℝ ∞ (aₙ n) (U n))
    (hJ : NativeBubbleFirstJets (E:=E) uₙ aₙ v a)
    (cap : ℝ≥0∞) (hCap : ∀ n,actualOpenDomainHoferEnergy α (uₙ n) (aₙ n) (U n)≤cap)
    (c : AdmissibleHoferCutoff) :
    (∫⁻ z,ENNReal.ofReal (nativeBubbleCutoffJet α v a c z) ∂volume)≤cap := by
  have hFatou := (native_bishop_C1_true_original_cutoff_fatou α hα hU hEx huₙ haₙ hJ c).2
  refine hFatou.trans ?_
  have hE (n : ℕ) : (∫⁻ z in U n,ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) c.toFun z) ∂volume)≤cap :=
    (le_iSup (fun c : AdmissibleHoferCutoff=>∫⁻ z in U n,
      ENNReal.ofReal (actualHoferDensity α (uₙ n) (aₙ n) c.toFun z) ∂volume) c).trans (hCap n)
  exact (liminf_le_liminf (Eventually.of_forall hE)).trans_eq (liminf_const cap)

#print axioms native_bishop_C1_original_cutoff_jet_signed_identity
#print axioms native_bishop_C1_original_cutoff_jet_nonnegative
#print axioms native_bishop_C1_true_original_cutoff_fatou
#print axioms native_bishop_C1_true_original_cutoff_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble

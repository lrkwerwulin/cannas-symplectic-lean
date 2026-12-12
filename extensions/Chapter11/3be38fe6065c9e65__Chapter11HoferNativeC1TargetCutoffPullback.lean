import CannasHarness.Chapter11HoferNativeBishopCayleyActualNonconstantLimit

/-! C¹ energy uses the genuine first-order pullback of the exterior
derivative of the smooth cutoff form in the fixed target chart.
It does not differentiate the merely continuous source pullback.
For smooth native source data the original exterior density agrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble Ch16LocalExteriorCalculus Ch27ActualPullback
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
local notation "L" => P→L[ℝ]W
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

def nativeHoferTargetChartCutoffForm (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ)
    (c : AdmissibleHoferCutoff) : Form W W 1 :=
  fun y=>c.toFun (a₀ y) • Form.pullback (E:=W) u₀ α y

def nativeHoferC1TargetPullbackDensity (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ)
    (g : P→W) (c : AdmissibleHoferCutoff) (z : P) : ℝ :=
  Form.eval₂ (Form.pullback (E:=P) g (Form.exteriorDerivative
    (nativeHoferTargetChartCutoffForm α u₀ a₀ c))) z domainS domainT

def nativeHoferC1TargetPullbackEnergy (α : Form E M 1) (u₀ : W→M) (a₀ : W→ℝ)
    (g : P→W) (A : Set P) : ℝ≥0∞ :=
  ⨆ c : AdmissibleHoferCutoff,
    ∫⁻ z in A, ENNReal.ofReal (nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z) ∂volume

theorem native_hofer_target_chart_cutoff_exterior_eval
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (c : AdmissibleHoferCutoff) (y : W) (hy : y∈T) (v w : W) :
    Form.eval₂ (Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c)) y v w =
      deriv c.toFun (a₀ y) *
        (fderiv ℝ a₀ y v*Form.eval₁ α (u₀ y) (mfderiv IW IE u₀ y w)-
         fderiv ℝ a₀ y w*Form.eval₁ α (u₀ y) (mfderiv IW IE u₀ y v))+
      c.toFun (a₀ y)*Form.eval₂ (Form.exteriorDerivative α) (u₀ y)
        (mfderiv IW IE u₀ y v) (mfderiv IW IE u₀ y w) := by
  let B : W→W [⋀^Fin 1]→L[ℝ]ℝ := fun y=>Form.pullback (E:=W) u₀ α y
  let φ := c.toFun∘a₀
  have hB : DifferentiableAt ℝ B y := (actual_local_pullback_contDiffAt α hα u₀ hT hu₀ y hy).differentiableAt (by simp)
  have hA := ((ha₀ y hy).contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
  have hC := c.smooth.differentiable (by simp) (a₀ y)
  have hφ : DifferentiableAt ℝ φ y := hC.comp y hA
  have hD : fderiv ℝ φ y =
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv c.toFun (a₀ y))).comp (fderiv ℝ a₀ y) :=
    ((hC.hasDerivAt.hasFDerivAt).comp y hA.hasFDerivAt).fderiv
  have hφ' (ξ : W) : fderiv ℝ φ y ξ=fderiv ℝ a₀ y ξ*deriv c.toFun (a₀ y) := by
    rw [hD,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  have h₁ (ξ : W) : Form.eval₁ B y ξ=Form.eval₁ α (u₀ y) (mfderiv IW IE u₀ y ξ) := by
    change α (u₀ y) (fun i=>mfderiv IW IE u₀ y (![ξ] i))=α (u₀ y) ![mfderiv IW IE u₀ y ξ]
    congr 1
    funext i
    fin_cases i
    rfl
  have h₂ : Form.eval₂ (Form.exteriorDerivative B) y v w=
      Form.eval₂ (Form.exteriorDerivative α) (u₀ y) (mfderiv IW IE u₀ y v) (mfderiv IW IE u₀ y w) := by
    have he := exteriorDerivative_pullback_onOpen u₀ hT hu₀ α hα y hy
    change Form.exteriorDerivative B y=_ at he
    unfold Form.eval₂
    rw [he]
    change Form.exteriorDerivative α (u₀ y) (fun i=>mfderiv IW IE u₀ y (![v,w] i))=
      Form.exteriorDerivative α (u₀ y) ![mfderiv IW IE u₀ y v,mfderiv IW IE u₀ y w]
    congr 1
    funext i
    fin_cases i <;> rfl
  change Form.eval₂ (Form.exteriorDerivative (fun y=>φ y • B y)) y v w=_
  rw [actual_cutoff_one_form_leibniz φ B y v w hφ hB,hφ',hφ',h₁,h₁,h₂]
  change _+c.toFun (a₀ y)*_ = _
  ring

theorem native_hofer_C1_target_pullback_is_original_jet
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (g : P→W) (c : AdmissibleHoferCutoff) (z : P) (hg : DifferentiableAt ℝ g z) (hz : g z∈T) :
    nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z =
      nativeBubbleCutoffJet α (u₀∘g) (a₀∘g) c z := by
  let D := fderiv ℝ g z
  have hA : fderiv ℝ (a₀∘g) z=(fderiv ℝ a₀ (g z)).comp D :=
    ((((ha₀ (g z) hz).contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z hg.hasFDerivAt).fderiv
  have hU : mfderiv IP IE (u₀∘g) z=(mfderiv IW IE u₀ (g z)).comp D :=
    ((((hu₀ (g z) hz).contMDiffAt (hT.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      hg.hasFDerivAt.hasMFDerivAt).mfderiv
  have hE : nativeHoferC1TargetPullbackDensity α u₀ a₀ g c z =
      Form.eval₂ (Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c))
        (g z) (D domainS) (D domainT) := by
    unfold nativeHoferC1TargetPullbackDensity Form.eval₂ Form.pullback
    rw [mfderiv_eq_fderiv]
    change (Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c) (g z))
      (fun i=>D (![domainS,domainT] i)) =
      (Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c) (g z)) ![D domainS,D domainT]
    apply congrArg
    funext i
    fin_cases i <;> rfl
  rw [hE,native_hofer_target_chart_cutoff_exterior_eval α hα u₀ a₀ hT hu₀ ha₀ c (g z) hz]
  unfold nativeBubbleCutoffJet
  simp only [Function.comp_apply,hA,hU,ContinuousLinearMap.comp_apply]
  rfl

theorem native_hofer_C1_target_cutoff_exterior_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (c : AdmissibleHoferCutoff) :
    ContinuousOn (fun y=>(show W [⋀^Fin 2]→L[ℝ]ℝ from
      Form.exteriorDerivative (nativeHoferTargetChartCutoffForm α u₀ a₀ c) y)) T := by
  let B : W→W [⋀^Fin 1]→L[ℝ]ℝ := fun y=>nativeHoferTargetChartCutoffForm α u₀ a₀ c y
  let A := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ W ℝ :
    (W→L[ℝ] W [⋀^Fin 1]→L[ℝ]ℝ)→L[ℝ] (W [⋀^Fin 2]→L[ℝ]ℝ))
  intro y hy
  have hB : ContDiffAt ℝ ∞ B y :=
    (c.smooth.contDiffAt.comp y ((ha₀ y hy).contDiffAt (hT.mem_nhds hy))).smul
      (actual_local_pullback_contDiffAt α hα u₀ hT hu₀ y hy)
  have hE := A.continuous.continuousAt.comp (hB.continuousAt_fderiv (by simp))
  exact hE.continuousWithinAt.congr (fun z _=> (exteriorDerivative_model (E:=W) B z))
    (exteriorDerivative_model (E:=W) B y)

#print axioms native_hofer_target_chart_cutoff_exterior_eval
#print axioms native_hofer_C1_target_pullback_is_original_jet
#print axioms native_hofer_C1_target_cutoff_exterior_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeBoundary

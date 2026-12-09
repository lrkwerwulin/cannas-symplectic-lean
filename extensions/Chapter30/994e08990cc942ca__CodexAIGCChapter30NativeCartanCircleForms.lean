import CannasHarness.CodexAIGCChapter30NativeCartanCircleAngular

/-! Actual smooth invariant forms for the multiplication circle:
constants and multiples of the normalized angular form. The
geometric exterior derivative is zero on these forms. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff Matrix InnerProductSpace ComplexConjugate
open CannasHarness.Smooth
open CannasHarness.Delzant.Ch29Hirzebruch (hirzCircleAngleD hirzCircleCoe_contMDiff)

namespace CannasHarness.Smooth.Ch30CartanCircle

local notation "I𝕊" => 𝓡 1
local notation "Iℂ" => 𝓘(ℝ,ℂ)

private def circleAngularAmbient : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  Complex.reCLM.smulRight Complex.imCLM - Complex.imCLM.smulRight Complex.reCLM

private theorem circleThetaLine_ambient (p : Circle) :
    cartanCircleThetaLine p = (circleAngularAmbient (p:ℂ)).comp (circleInclusionD p) := by
  ext v
  change (conj (p:ℂ)*circleInclusionD p v).im =
    ((p:ℂ).re*(circleInclusionD p v).im - (p:ℂ).im*(circleInclusionD p v).re)
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem cartanCircleTheta_isSmooth : Form.IsSmooth cartanCircleTheta := by
  intro p x hx
  let e := chartAt CircleModel p
  let f : CircleModel → ℂ := circleComplexInclusion ∘ e.symm
  have hι : ContMDiff I𝕊 Iℂ ∞ circleComplexInclusion := hirzCircleCoe_contMDiff
  have hE {y : CircleModel} (hy : y ∈ e.target) : ContMDiffAt I𝕊 I𝕊 ∞ e.symm y :=
    ((contMDiffOn_chart_symm (I := I𝕊) (n := ∞) (x := p)) _ hy).contMDiffAt
      (e.open_target.mem_nhds hy)
  have hf : ContDiffAt ℝ ∞ f x := ((hι (e.symm x)).comp x (hE hx)).contDiffAt
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := CircleModel)
    (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  let a : CircleModel → CircleModel [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ L ((circleAngularAmbient (f y)).comp (fderiv ℝ f y))
  have ha : ContDiffAt ℝ ∞ a x :=
    L.contDiff.contDiffAt.comp x ((circleAngularAmbient.contDiff.comp_contDiffAt x hf).clm_comp
      (hf.fderiv_right (by simp)))
  apply (ha.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [e.open_target.mem_nhds hx] with y hy
  have hDy := mfderiv_comp y ((hι (e.symm y)).mdifferentiableAt (by simp))
    ((hE hy).mdifferentiableAt (by simp))
  have hD : fderiv ℝ f y =
      (circleInclusionD (e.symm y)).comp (mfderiv I𝕊 I𝕊 e.symm y) := by
    rw [mfderiv_eq_fderiv] at hDy
    exact hDy
  apply ContinuousAlternatingMap.ext
  intro v
  change (cartanCircleThetaLine (e.symm y)) (mfderiv I𝕊 I𝕊 e.symm y (v 0)) =
    circleAngularAmbient (f y) (fderiv ℝ f y (v 0))
  rw [circleThetaLine_ambient,hD]
  rfl

/-- Every 2-form and higher is zero on the literal 1-manifold. -/
theorem cartanCircle_highForm_zero (k : ℕ) (α : CircleForm (k+2)) : α = 0 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  let v' : Fin (k+2) → CircleModel := v
  have hv : ¬ LinearIndependent ℝ v' := by
    intro h
    have hh := h.fintype_card_le_finrank
    have e : Module.finrank ℝ CircleModel = 1 := by simp
    rw [e,Fintype.card_fin] at hh
    omega
  exact (α p).toAlternatingMap.map_linearDependent v hv

def cartanCircleConstant (c : ℝ) : CircleForm 0 :=
  fun p ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I𝕊 p) (Fin 0) c

def cartanCircleZeroValue (α : CircleForm 0) (p : Circle) : ℝ := α p 0

theorem cartanCircleConstant_value (c : ℝ) (p : Circle) :
    cartanCircleZeroValue (cartanCircleConstant c) p = c := by
  simp [cartanCircleZeroValue,cartanCircleConstant]

private theorem cartanCircleEmpty_pullback (f : Circle → Circle) (α : CircleForm 0) (p : Circle) :
    cartanCircleZeroValue (Form.pullback (E := CircleModel) f α) p = cartanCircleZeroValue α (f p) := by
  let v : Fin 0 → TangentSpace I𝕊 (f p) := fun i ↦ Fin.elim0 i
  have hr : (mfderiv I𝕊 I𝕊 f p : CircleModel → CircleModel) ∘
      (0 : Fin 0 → CircleModel) = v := Subsingleton.elim _ _
  change α (f p) ((mfderiv I𝕊 I𝕊 f p : CircleModel → CircleModel) ∘
    (0 : Fin 0 → CircleModel)) = _
  rw [hr]
  exact congrArg (α (f p)) (Subsingleton.elim _ _)

theorem cartanCircleConstant_invariant (c : ℝ) (g : Circle) :
    Form.pullback (E := CircleModel) (circleLeft g) (cartanCircleConstant c) = cartanCircleConstant c := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  change cartanCircleZeroValue (Form.pullback (E := CircleModel) (circleLeft g)
    (cartanCircleConstant c)) p = cartanCircleZeroValue (cartanCircleConstant c) p
  rw [cartanCircleEmpty_pullback,cartanCircleConstant_value,cartanCircleConstant_value]

private theorem cartanCircleConstant_inChart (c : ℝ) (p : Circle) :
    Form.inChart (cartanCircleConstant c) p =
      Function.const CircleModel (ContinuousAlternatingMap.constOfIsEmpty ℝ CircleModel (Fin 0) c) := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  change (cartanCircleConstant c ((chartAt CircleModel p).symm y)) _ = _
  simp [cartanCircleConstant]

theorem cartanCircleConstant_isSmooth (c : ℝ) : Form.IsSmooth (cartanCircleConstant c) := by
  intro p
  rw [cartanCircleConstant_inChart]
  exact contDiffOn_const

theorem cartanCircleConstant_exteriorDerivative (c : ℝ) :
    Form.exteriorDerivative (cartanCircleConstant c) = 0 := by
  funext p
  let e := chartAt CircleModel p
  have h : extDerivWithin (Form.inChart (cartanCircleConstant c) p) e.target (e p) = 0 := by
    rw [cartanCircleConstant_inChart]
    unfold extDerivWithin
    rw [fderivWithin_const]
    apply ContinuousAlternatingMap.ext
    intro v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  change (extDerivWithin (Form.inChart (cartanCircleConstant c) p) e.target (e p)).compContinuousLinearMap
    (mfderiv I𝕊 I𝕊 e p) = _
  rw [h]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

def CartanCircleInvariant (k : ℕ) (α : CircleForm k) : Prop :=
  ∀ g : Circle, Form.pullback (E := CircleModel) (circleLeft g) α = α

theorem cartanCircleInvariant_zero (α : CircleForm 0) (h : CartanCircleInvariant 0 α) :
    α = cartanCircleConstant (cartanCircleZeroValue α 1) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = 0 := Subsingleton.elim _ _
  rw [hv]
  have he := congrArg (fun β : CircleForm 0 ↦ cartanCircleZeroValue β 1) (h p)
  rw [cartanCircleEmpty_pullback] at he
  change cartanCircleZeroValue α (p*1) = _ at he
  rw [mul_one] at he
  change cartanCircleZeroValue α p = cartanCircleZeroValue (cartanCircleConstant _) p
  rw [cartanCircleConstant_value,he]

def cartanCircleOneValue (α : CircleForm 1) (p : Circle) : ℝ :=
  Form.eval₁ α p (cartanCircleGenerator p)

private theorem cartanCircleGenerator_one : cartanCircleGenerator 1 = hirzCircleAngleD 1 := by
  have h : (fun t : ℝ ↦ Circle.exp t * (1:Circle)) = Circle.exp :=
    funext (fun t ↦ mul_one (Circle.exp t))
  exact congrArg (fun f : ℝ → Circle ↦
    (mfderiv 𝓘(ℝ,ℝ) I𝕊 f 0 : ℝ →L[ℝ] CircleModel) (1:ℝ)) h

private def circleOneCLM (α : CircleForm 1) (p : Circle) : CircleModel →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := CircleModel)
    (F := ℝ) (0 : Fin 1)).symm (α p)

private theorem circleOneCLM_eval (α : CircleForm 1) (p : Circle) (v : CircleModel) :
    circleOneCLM α p v = Form.eval₁ α p v := by
  change α p (fun _ ↦ v) = α p ![v]
  congr 1
  funext j
  fin_cases j
  rfl

theorem cartanCircleInvariant_one (α : CircleForm 1) (h : CartanCircleInvariant 1 α) :
    α = (cartanCircleOneValue α 1) • cartanCircleTheta := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv]
  let w : CircleModel := v 0
  have hI : cartanCircleOneValue α p = cartanCircleOneValue α 1 := by
    have he := congrArg (fun β : CircleForm 1 ↦ cartanCircleOneValue β 1) (h p)
    let D : CircleModel →L[ℝ] CircleModel := mfderiv I𝕊 I𝕊 (circleLeft p) 1
    have hVec : (D : CircleModel → CircleModel) ∘ ![cartanCircleGenerator 1] =
      ![D (cartanCircleGenerator 1)] := by
      funext j
      fin_cases j
      rfl
    change α (circleLeft p 1) ((D : CircleModel → CircleModel) ∘ ![cartanCircleGenerator 1]) = _ at he
    have hh : Form.eval₁ α (circleLeft p 1) (D (cartanCircleGenerator 1)) =
        cartanCircleOneValue α 1 :=
      (congrArg (fun t : Fin 1 → CircleModel ↦ α (circleLeft p 1) t) hVec).symm.trans he
    have hD : D (cartanCircleGenerator 1) = cartanCircleGenerator p :=
      (congrArg (D : CircleModel → CircleModel) cartanCircleGenerator_one).trans
        (cartanCircleGenerator_left p).symm
    change Form.eval₁ α p (cartanCircleGenerator p) = _
    calc
      _ = Form.eval₁ α (p*1) (cartanCircleGenerator p) :=
        congrArg (fun q : Circle ↦ Form.eval₁ α q (cartanCircleGenerator p)) (mul_one p).symm
      _ = Form.eval₁ α (p*1) (D (cartanCircleGenerator 1)) :=
        congrArg (fun W : CircleModel ↦ Form.eval₁ α (p*1) W) hD.symm
      _ = _ := hh
  change Form.eval₁ α p w = (cartanCircleOneValue α 1) * Form.eval₁ cartanCircleTheta p w
  rw [← circleOneCLM_eval]
  have eg : circleOneCLM α p (cartanCircleGenerator p) = cartanCircleOneValue α p :=
    circleOneCLM_eval α p _
  have he := congrArg (circleOneCLM α p) (cartanCircleGenerator_spans p w)
  rw [map_smul,eg,hI,smul_eq_mul] at he
  change circleOneCLM α p w = _ * cartanCircleThetaLine p w
  exact he.trans (mul_comm _ _)

theorem cartanCircleTheta_exteriorDerivative :
    Form.exteriorDerivative cartanCircleTheta = 0 :=
  cartanCircle_highForm_zero 0 _

end CannasHarness.Smooth.Ch30CartanCircle

import CannasHarness.CodexAIGCChapter25NativeHopfSphereDiffeomorph

/-! The actual earlier Hopf bundle carries the exact normalized
connection A=2α. It is smooth, invariant under the true circle action,
and evaluates to one on the true angle-parameter generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff InnerProductSpace
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

local notation "S₃" => ReebUnitSphere 1
local notation "A₃" => ReebSphereAmbient 1
local notation "V₃" => SphereModel 1
local notation "I₃" => 𝓡 3
local notation "J₃" => 𝓘(ℝ,A₃)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

local instance dimHopfConnectionS3 : Fact (Module.finrank ℝ A₃ = 3+1) := ⟨by simp⟩

/-- The angle, rather than the Reeb time, fixes the normalization. -/
def hopfConnection : Form V₃ S₃ 1 := (2:ℝ) • sphereAlpha 1

theorem hopfConnection_eval (p : S₃) (v : TangentSpace I₃ p) :
    Form.eval₁ hopfConnection p v = ⟪quarterTurn 1 p.val,spherePush 1 p v⟫_ℝ := by
  unfold hopfConnection
  change 2 * Form.eval₁ (sphereAlpha 1) p v = _
  rw [sphereAlpha_eval]
  ring

theorem hopfAngle_eq_rotate (t : ℝ) (p : S₃) :
    hopfCircleScale 1 (Circle.exp t) p = rotate 1 (t/2) p := by
  apply Subtype.ext
  change hopfCircleAmbient 1 (Circle.exp t) p.val = ambientRotate 1 (t/2) p.val
  rw [hopfCircleAmbient,ambientRotate,Circle.coe_exp,Complex.exp_mul_I]
  simp [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin,show 2*(t/2)=t by ring]

/-- Intrinsic fundamental vector from the actual circle-angle orbit. -/
def hopfAngleGenerator (p : S₃) : TangentSpace I₃ p :=
  mfderiv Iᵣ I₃ (fun t : ℝ ↦ hopfCircleScale 1 (Circle.exp t) p) 0 (1:ℝ)

theorem hopfAngleGenerator_push (p : S₃) :
    spherePush 1 p (hopfAngleGenerator p) = quarterTurn 1 p.val := by
  let f : ℝ → S₃ := fun t ↦ hopfCircleScale 1 (Circle.exp t) p
  let b : S₃ → A₃ := fun q ↦ q.val
  have hf : ContMDiff Iᵣ I₃ ∞ f :=
    (hopfCircleScale_contMDiff 1).comp
      (contMDiff_circleExp.prodMk (contMDiff_const (c := p)))
  have hb : ContMDiff I₃ J₃ ∞ b := contMDiff_coe_sphere
  have hp : f 0 = p := by simp [f,Circle.exp_zero,hopfCircleScale_one]
  have hd : HasDerivAt (fun t : ℝ ↦ t/2) (1/2) 0 := (hasDerivAt_id 0).div_const 2
  have hr := (ambientRotate_hasDerivAt 1 ((0:ℝ)/2) p.val).scomp (0:ℝ) hd
  have hq : b ∘ f = fun t : ℝ ↦ ambientRotate 1 (t/2) p.val :=
    funext (fun t ↦ congrArg Subtype.val (hopfAngle_eq_rotate t p))
  have hv : (1/2:ℝ) • (2:ℝ) • quarterTurn 1 (ambientRotate 1 ((0:ℝ)/2) p.val) =
      quarterTurn 1 p.val := by
    norm_num [ambientRotate,smul_smul]
  rw [hv] at hr
  have he : HasDerivAt (b ∘ f) (quarterTurn 1 p.val) 0 := by
    rw [hq]
    exact hr
  have hc := mfderiv_comp 0 (hb.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
    (f := f) (g := b)
  rw [mfderiv_eq_fderiv,he.hasFDerivAt.fderiv,hp] at hc
  have h0 := congrArg (fun L : ℝ →L[ℝ]A₃ ↦ L (1:ℝ)) hc
  change (1:ℝ) • quarterTurn 1 p.val = spherePush 1 p (hopfAngleGenerator p) at h0
  simpa only [one_smul] using h0.symm

theorem hopfAngleGenerator_eq_halfReeb (p : S₃) :
    hopfAngleGenerator p = (1/2:ℝ) • reebTangent 1 p := by
  apply spherePush_injective 1 p
  rw [hopfAngleGenerator_push,map_smul,reebTangent_push,smul_smul]
  norm_num

theorem hopfConnection_normalized (p : S₃) :
    Form.eval₁ hopfConnection p (hopfAngleGenerator p) = 1 := by
  rw [hopfConnection_eval,hopfAngleGenerator_push,inner_quarterTurn_quarterTurn,
    real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp p.property,one_pow]

private def fixedCircleCLM (g : Circle) : A₃ →L[ℝ] A₃ :=
  (g : ℂ).re • ContinuousLinearMap.id ℝ A₃ + (g : ℂ).im • quarterTurn 1

private theorem fixedCircleCLM_apply (g : Circle) (p : A₃) :
    fixedCircleCLM g p = hopfCircleAmbient 1 g p := rfl

private theorem fixedCircleCLM_J (g : Circle) (p : A₃) :
    quarterTurn 1 (fixedCircleCLM g p) = fixedCircleCLM g (quarterTurn 1 p) := by
  change quarterTurn 1 ((g:ℂ).re • p + (g:ℂ).im • quarterTurn 1 p) =
    (g:ℂ).re • quarterTurn 1 p + (g:ℂ).im • quarterTurn 1 (quarterTurn 1 p)
  rw [map_add,map_smul,map_smul]

private theorem fixedCircleCLM_preserves_inner (g : Circle) (p q : A₃) :
    ⟪fixedCircleCLM g p,fixedCircleCLM g q⟫_ℝ = ⟪p,q⟫_ℝ := by
  have hg : (g:ℂ).re*(g:ℂ).re + (g:ℂ).im*(g:ℂ).im = 1 := by
    have h := g.normSq_coe
    rw [Complex.normSq_apply] at h
    exact h
  have hSkew : ⟪p,quarterTurn 1 q⟫_ℝ = -⟪quarterTurn 1 p,q⟫_ℝ := by
    rw [show ⟪p,quarterTurn 1 q⟫_ℝ = ⟪quarterTurn 1 q,p⟫_ℝ from real_inner_comm _ _,
      inner_quarterTurn,inner_quarterTurn,
      Fin.sum_univ_two,Fin.sum_univ_two]
    ring
  change ⟪(g:ℂ).re • p + (g:ℂ).im • quarterTurn 1 p,
      (g:ℂ).re • q + (g:ℂ).im • quarterTurn 1 q⟫_ℝ = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    inner_quarterTurn_quarterTurn,hSkew]
  linear_combination ⟪p,q⟫_ℝ * hg

private theorem fixedCircle_push (g : Circle) (p : S₃) (v : TangentSpace I₃ p) :
    spherePush 1 (hopfCircleScale 1 g p) (mfderiv I₃ I₃ (hopfCircleScale 1 g) p v) =
      fixedCircleCLM g (spherePush 1 p v) := by
  let f := hopfCircleScale 1 g
  let j : S₃ → A₃ := fun p ↦ p.val
  have hf : ContMDiff I₃ I₃ ∞ f :=
    (hopfCircleScale_contMDiff 1).comp (contMDiff_const.prodMk contMDiff_id)
  have hj : ContMDiff I₃ J₃ ∞ j := contMDiff_coe_sphere
  have he : j ∘ f = fixedCircleCLM g ∘ j := rfl
  have h := congrArg (fun k : S₃ → A₃ ↦ mfderiv I₃ J₃ k p v) he
  rw [mfderiv_comp p (hj.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)),
    mfderiv_comp p (fixedCircleCLM g).differentiableAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp)),ContinuousLinearMap.mfderiv_eq] at h
  exact h

theorem hopfConnection_invariant (g : Circle) :
    Form.pullback (hopfCircleScale 1 g) hopfConnection = hopfConnection := by
  funext p
  ext v
  have hv : v = ![v 0] := by funext i; fin_cases i; rfl
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  let L := mfderiv I₃ I₃ (hopfCircleScale 1 g) p
  have he : L ∘ ![v 0] = ![L (v 0)] := by funext i; fin_cases i; rfl
  change hopfConnection (hopfCircleScale 1 g p) (L ∘ ![v 0]) = hopfConnection p ![v 0]
  rw [he]
  change Form.eval₁ hopfConnection (hopfCircleScale 1 g p) (L (v 0)) =
    Form.eval₁ hopfConnection p (v 0)
  rw [hopfConnection_eval,hopfConnection_eval,fixedCircle_push]
  change ⟪quarterTurn 1 (fixedCircleCLM g p.val),fixedCircleCLM g (spherePush 1 p (v 0))⟫_ℝ =
    ⟪quarterTurn 1 p.val,spherePush 1 p (v 0)⟫_ℝ
  rw [fixedCircleCLM_J,fixedCircleCLM_preserves_inner]

/-- Smooth chart coefficients of the genuine normalized connection. -/
theorem hopfConnection_smooth : Form.IsSmooth hopfConnection := by
  intro p z hz
  let c := chartAt V₃ p
  let f : V₃ → A₃ := fun x ↦ (c.symm x).val
  have hc : ContMDiffAt 𝓘(ℝ,V₃) I₃ ∞ c.symm z :=
    (contMDiffOn_chart_symm (I := I₃) z hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hι : ContMDiff I₃ J₃ ∞ (fun x : S₃ ↦ x.val) := contMDiff_coe_sphere
  have hf : ContDiffAt ℝ ∞ f z := (hι.contMDiffAt.comp z hc).contDiffAt
  let L : (V₃ →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (V₃ [⋀^Fin 1]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  let g : V₃ → V₃ [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦
    L (((innerSL ℝ) (quarterTurn 1 (f x))).comp (fderiv ℝ f x))
  have hg : ContDiffAt ℝ ∞ g z := by
    have hJ := (quarterTurn 1).contDiff.contDiffAt.comp z hf
    have hB := (innerSL ℝ : A₃ →L[ℝ] A₃ →L[ℝ] ℝ).contDiff.contDiffAt.comp z hJ
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
    exact L.toContinuousLinearEquiv.contDiff.contDiffAt.comp z (hB.clm_comp hd)
  have he : Form.inChart hopfConnection p =ᶠ[𝓝 z] g := by
    filter_upwards [c.open_target.mem_nhds hz] with x hx
    ext v
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv]
    let D := mfderiv 𝓘(ℝ,V₃) I₃ c.symm x
    have heq : D ∘ ![v 0] = ![D (v 0)] := by funext j; fin_cases j; rfl
    change hopfConnection (c.symm x) (D ∘ ![v 0]) =
      ⟪quarterTurn 1 (f x),fderiv ℝ f x (v 0)⟫_ℝ
    rw [heq]
    change Form.eval₁ hopfConnection (c.symm x) (D (v 0)) = _
    rw [hopfConnection_eval]
    have hcs : ContMDiffAt 𝓘(ℝ,V₃) I₃ ∞ c.symm x :=
      (contMDiffOn_chart_symm (I := I₃) x hx).contMDiffAt (c.open_target.mem_nhds hx)
    have hmd := hcs.mdifferentiableAt (by simp)
    have hh := mfderiv_comp x (hι.mdifferentiableAt (by simp)) hmd
    change mfderiv 𝓘(ℝ,V₃) J₃ f x = (spherePush 1 (c.symm x)).comp D at hh
    rw [mfderiv_eq_fderiv] at hh
    rw [hh]
    rfl
  exact (hg.congr_of_eventuallyEq he).contDiffWithinAt

end CannasHarness.Smooth.Ch25Hopf

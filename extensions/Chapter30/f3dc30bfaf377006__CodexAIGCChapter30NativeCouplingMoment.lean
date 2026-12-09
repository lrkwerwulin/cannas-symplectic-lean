import CannasHarness.CodexAIGCChapter30NativeTwoFormWedgeAlgebra
import CannasHarness.CodexAIGCChapter30NativeCartanMomentFunctions
import CannasHarness.CodexAIGCChapter30NativeCartanLeibnizCurvatureCommutes
import CannasHarness.CodexAIGCChapter30NativeDeRhamFlowCurvature

/-! The actual scalar projection is the moment on the literal coupling
cylinder of Cannas p201:b004. We use the real signed native forms
on the actual product manifold, and record the source's period-one scale. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxSynthPendingDepth 6

noncomputable section
open scoped ContDiff Manifold Topology
open Set Function ContinuousAlternatingMap
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeConnectionComparison

namespace CannasHarness.Smooth.Ch30NativeCouplingMoment

section ProductRule
variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold 𝓘(ℝ,H) ∞ X]

omit [IsManifold 𝓘(ℝ,H) ∞ X] in
private theorem wedgeOne_function_eq (α : Form H X 1) (f : X → ℝ) :
    nativeWedgeOne α (nativeFunctionForm f) = fun p => f p • α p := by
  funext p
  let A : NativeAlt H 1 := α p
  apply ContinuousAlternatingMap.ext
  intro v
  change wedgeCovector (nativeOneCovector A) (nativeFunctionForm (E := H) f p) v = f p * A v
  rw [wedgeCovector_apply,Fin.sum_univ_one,nativeOneCovector_apply,nativeFunctionForm_apply]
  have hv : (![v 0] : Fin 1 → H) = v := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change (-1 : ℝ)^(0 : ℕ) * (A v * f p) = f p * A v
  simp [mul_comm]

omit [IsManifold 𝓘(ℝ,H) ∞ X] in
private theorem wedgeTwo_function_eq (Ω : Form H X 2) (f : X → ℝ) :
    formWedgeTwo Ω (nativeFunctionForm f) = fun p => f p • Ω p := by
  funext p
  let A : NativeAlt H 2 := Ω p
  let B : NativeAlt H 0 := constOfIsEmpty ℝ H (Fin 0) 1
  let S : NativeAlt H 0 := nativeFunctionForm f p
  have hf : S = f p • B := by
    apply ContinuousAlternatingMap.ext
    intro v
    change f p = f p * 1
    rw [mul_one]
  change wedgeTwo A S = f p • A
  rw [hf,show wedgeTwo A (f p • B) = f p • wedgeTwo A B from
    (wedgeTwoRight A).map_smul (f p) B, wedgeTwo_unit A]

omit [IsManifold 𝓘(ℝ,H) ∞ X] in
private theorem wedgeOne_eval (α β : Form H X 1) (p : X) (u v : H) :
    Form.eval₂ (nativeWedgeOne α β) p u v =
      Form.eval₁ α p u * Form.eval₁ β p v - Form.eval₁ α p v * Form.eval₁ β p u := by
  let A : NativeAlt H 1 := α p
  let B : NativeAlt H 1 := β p
  change wedgeCovector (nativeOneCovector A) B ![u,v] =
    A ![u] * B ![v] - A ![v] * B ![u]
  rw [wedgeCovector_apply,Fin.sum_univ_two]
  have hv : (0 : Fin 2).removeNth (![u,v] : Fin 2 → H) = ![v] := by
    funext i
    fin_cases i
    rfl
  have hu : (1 : Fin 2).removeNth (![u,v] : Fin 2 → H) = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [hv,hu,nativeOneCovector_apply,nativeOneCovector_apply]
  change (-1 : ℝ)^0 * (A ![u] * B ![v]) +
    (-1 : ℝ)^1 * (A ![v] * B ![u]) = _
  ring

private theorem dvariableScale_eval (α : Form H X 1) (hα : α.IsSmooth)
    (f : X → ℝ) (hf : ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℝ) ∞ f) (p : X) (u v : H) :
    Form.eval₂ (Form.exteriorDerivative (fun p => f p • α p)) p u v =
      f p * Form.eval₂ α.exteriorDerivative p u v +
      (show ℝ from mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f p u) * Form.eval₁ α p v -
      (show ℝ from mfderiv 𝓘(ℝ,H) 𝓘(ℝ,ℝ) f p v) * Form.eval₁ α p u := by
  have h := nativeWedgeOne_exteriorDerivative α (nativeFunctionForm f) hα
    (nativeFunctionForm_isSmooth f hf)
  rw [wedgeOne_function_eq,wedgeTwo_function_eq] at h
  have hd := congrArg (fun A : Form H X 2 => Form.eval₂ A p u v) h
  change _ = f p * Form.eval₂ α.exteriorDerivative p u v -
    Form.eval₂ (nativeWedgeOne α (nativeFunctionForm f).exteriorDerivative) p u v at hd
  rw [wedgeOne_eval, nativeFunctionForm_derivative_eval f hf,
    nativeFunctionForm_derivative_eval f hf] at hd
  rw [hd]
  ring

end ProductRule

section Cylinder

variable {E F Z B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Z] [ChartedSpace E Z]
  [IsManifold 𝓘(ℝ,E) ∞ Z] [TopologicalSpace B] [ChartedSpace F B]

local instance cylinderCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd E ℝ) (Z × ℝ))

local instance cylinderManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,ℝ)) Z ℝ

local notation "IZ" => 𝓘(ℝ,E)
local notation "IB" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,E × ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylFst_smooth : ContMDiff IC IZ ∞ (@Prod.fst Z ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylSnd_smooth : ContMDiff IC IR ∞ (@Prod.snd Z ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylFst_deriv (p : Z × ℝ) :
    (mfderiv IC IZ Prod.fst p : (E × ℝ) →L[ℝ] E) = ContinuousLinearMap.fst ℝ E ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_fst

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylSnd_deriv (p : Z × ℝ) :
    (mfderiv IC IR Prod.snd p : (E × ℝ) →L[ℝ] ℝ) = ContinuousLinearMap.snd ℝ E ℝ := by
  rw [modelWithCornersSelf_prod]
  exact mfderiv_snd

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- Actual old p201 coupling expression, with the same product
atlas and the literal `Form.pullback` and `Form.exteriorDerivative`. -/
def nativeCouplingCylinderForm (π : Z → B) (Ω : Form F B 2) (α : Form E Z 1) :
    Form (E × ℝ) (Z × ℝ) 2 :=
  let α₀ : Form (E × ℝ) (Z × ℝ) 1 := Form.pullback Prod.fst α
  Form.pullback (fun p : Z × ℝ => π p.1) Ω -
    Form.exteriorDerivative (fun p : Z × ℝ => p.2 • α₀ p)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylPull₁_eval (α : Form E Z 1) (p : Z × ℝ) (u : E × ℝ) :
    Form.eval₁ (Form.pullback (E := E × ℝ) Prod.fst α) p u = Form.eval₁ α p.1 u.1 := by
  unfold Form.eval₁ Form.pullback
  rw [cylFst_deriv]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylPull₂_eval (Ω : Form E Z 2) (p : Z × ℝ) (u v : E × ℝ) :
    Form.eval₂ (Form.pullback (E := E × ℝ) Prod.fst Ω) p u v = Form.eval₂ Ω p.1 u.1 v.1 := by
  unfold Form.eval₂ Form.pullback
  rw [cylFst_deriv]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylPullBase_eval (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (Ω : Form F B 2) (p : Z × ℝ) (u v : E × ℝ) :
    Form.eval₂ (Form.pullback (E := E × ℝ) (fun p : Z × ℝ => π p.1) Ω) p u v =
      Form.eval₂ Ω (π p.1) ((mfderiv IZ IB π p.1 : E →L[ℝ] F) u.1)
        ((mfderiv IZ IB π p.1 : E →L[ℝ] F) v.1) := by
  have h := mfderiv_comp p ((hπ p.1).mdifferentiableAt (by simp))
    ((cylFst_smooth (E := E) (Z := Z) p).mdifferentiableAt (by simp))
  rw [cylFst_deriv] at h
  unfold Form.eval₂ Form.pullback
  rw [show (fun q : Z × ℝ => π q.1) = π ∘ Prod.fst from rfl,h,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Pointwise sound decomposition of the actual model tensor.
In particular this still works before identifying curvature with a
separately descended base curvature form. -/
theorem nativeCouplingCylinder_eval (π : Z → B) (hπ : ContMDiff IZ IB ∞ π)
    (Ω : Form F B 2) (α : Form E Z 1) (hα : α.IsSmooth)
    (p : Z × ℝ) (u v : E × ℝ) :
    Form.eval₂ (nativeCouplingCylinderForm π Ω α) p u v =
      Form.eval₂ Ω (π p.1) ((mfderiv IZ IB π p.1 : E →L[ℝ] F) u.1)
        ((mfderiv IZ IB π p.1 : E →L[ℝ] F) v.1) -
      p.2 * Form.eval₂ α.exteriorDerivative p.1 u.1 v.1 +
      Form.eval₁ α p.1 u.1 * v.2 - Form.eval₁ α p.1 v.1 * u.2 := by
  let A : Form (E × ℝ) (Z × ℝ) 1 := Form.pullback Prod.fst α
  have hA : A.IsSmooth := nativePullback_isSmooth α hα cylFst_smooth
  have h := dvariableScale_eval A hA (@Prod.snd Z ℝ) cylSnd_smooth p u v
  rw [cylSnd_deriv,show A.exteriorDerivative =
      Form.pullback (E := E × ℝ) Prod.fst α.exteriorDerivative from
      (nativeExteriorDerivative_pullback α hα cylFst_smooth),
    cylPull₁_eval,cylPull₁_eval,cylPull₂_eval] at h
  change Form.eval₂ (Form.pullback (E := E × ℝ) (fun q : Z × ℝ => π q.1) Ω) p u v -
    Form.eval₂ (Form.exteriorDerivative (fun p => p.2 • A p)) p u v = _
  rw [cylPullBase_eval π hπ,h]
  change _ - (p.2 * _ + u.2 * _ - v.2 * _) = _
  ring

variable {a : NativeCircleAction E Z}

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- The actual circle acts on the first factor and fixes the real
moment coordinate. -/
def nativeCouplingCylinderAction (a : NativeCircleAction E Z) :
    NativeCircleAction (E × ℝ) (Z × ℝ) where
  act g p := (a.act g p.1,p.2)
  unit p := Prod.ext (a.unit p.1) rfl
  mul g h p := Prod.ext (a.mul g h p.1) rfl
  smooth := by
    rw [modelWithCornersSelf_prod]
    have hpair : ContMDiff ((𝓡 1).prod IC) ((𝓡 1).prod IZ) ∞
        (fun q : Circle × (Z × ℝ) => (q.1,q.2.1)) :=
      contMDiff_fst.prodMk (cylFst_smooth.comp contMDiff_snd)
    exact (a.smooth.comp hpair).prodMk (cylSnd_smooth.comp contMDiff_snd)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeCouplingCylinderAction_generator (a : NativeCircleAction E Z) (p : Z × ℝ) :
    (nativeCouplingCylinderAction a).generator p = (a.generator p.1,0) := by
  change (mfderiv IR IC (fun t => (a.orbitCurve p.1 t,p.2)) 0 : ℝ →L[ℝ] (E × ℝ)) (1 : ℝ) = _
  have h := mfderiv_prodMk ((a.orbitCurve_smooth p.1 0).mdifferentiableAt (by simp))
    (mdifferentiableAt_const : MDifferentiableAt IR IR (fun _ : ℝ => p.2) 0)
  rw [← modelWithCornersSelf_prod,mfderiv_const] at h
  have hz : (mfderiv IR IC (fun t => (a.orbitCurve p.1 t,p.2)) 0 : ℝ →L[ℝ] (E × ℝ)) =
      (show ℝ →L[ℝ] E from mfderiv IR IZ (a.orbitCurve p.1) 0).prod
      (0 : ℝ →L[ℝ] ℝ) := h
  rw [hz]
  rfl

/-- The source coupling form with any stated constant normalization
of the invariant connection. Its contraction is the same constant
times the differential of the actual second projection. -/
theorem nativeCouplingCylinder_contract (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (θ : NativeCircleConnection a) (c : ℝ)
    (p : Z × ℝ) (v : E × ℝ) :
    Form.eval₂ (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) p
      ((nativeCouplingCylinderAction a).generator p) v = c * v.2 := by
  have h := nativeCouplingCylinder_eval P.proj P.smooth Ω (c • θ.oneForm)
    (nativeFormSmooth_smul c θ.smooth) p (a.generator p.1,0) v
  rw [nativeCouplingCylinderAction_generator,h]
  have hD : Form.eval₂ θ.oneForm.exteriorDerivative p.1 (a.generator p.1) v.1 = 0 :=
    θ.curvature_horizontal p.1 ![a.generator p.1,v.1] 0 rfl
  have hD' : Form.eval₂ (c • θ.oneForm).exteriorDerivative p.1 (a.generator p.1) v.1 = 0 := by
    rw [nativeExteriorDerivative_smul]
    change c * Form.eval₂ θ.oneForm.exteriorDerivative p.1 (a.generator p.1) v.1 = 0
    rw [hD,mul_zero]
  have hPr : Form.eval₂ Ω (P.proj p.1) (P.projD p.1 (a.generator p.1)) (P.projD p.1 v.1) = 0 := by
    rw [show P.projD p.1 (a.generator p.1) = 0 from P.vertical p.1]
    exact (show NativeAlt F 2 from Ω (P.proj p.1)).map_coord_zero 0 rfl
  have ha : Form.eval₁ (c • θ.oneForm) p.1 (a.generator p.1) = c := by
    change c * Form.eval₁ θ.oneForm p.1 (a.generator p.1) = c
    rw [θ.normalized,mul_one]
  change Form.eval₂ Ω (P.proj p.1) (P.projD p.1 (a.generator p.1)) (P.projD p.1 v.1) -
    p.2 * Form.eval₂ (c • θ.oneForm).exteriorDerivative p.1 (a.generator p.1) v.1 +
    Form.eval₁ (c • θ.oneForm) p.1 (a.generator p.1) * v.2 -
    Form.eval₁ (c • θ.oneForm) p.1 v.1 * 0 = _
  rw [hPr,hD',ha]
  ring

/-- The equality of native forms, in the radian normalization
where the connection evaluates to one on the radian generator. -/
theorem nativeCouplingCylinder_moment (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (θ : NativeCircleConnection a) :
    NativeCircleHamiltonianEquation (nativeCouplingCylinderAction a)
      (nativeCouplingCylinderForm P.proj Ω θ.oneForm) (@Prod.snd Z ℝ) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → E × ℝ) = v := by
    funext i
    fin_cases i
    rfl
  rw [← hv]
  change Form.eval₁ (nativeFunctionForm (@Prod.snd Z ℝ)).exteriorDerivative p (v 0) =
    Form.eval₁ ((nativeCouplingCylinderAction a).insert
      (nativeCouplingCylinderForm P.proj Ω θ.oneForm)) p (v 0)
  rw [nativeFunctionForm_derivative_eval _ cylSnd_smooth,nativeInsertion_two_eval,cylSnd_deriv]
  have h := nativeCouplingCylinder_contract P Ω θ 1 p (v 0)
  simp only [one_smul,one_mul] at h
  exact h.symm

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
/-- The real time vector, computed from the literal period-one action
t ↦ exp(2πt) of the same underlying circle. -/
def nativeCouplingPeriodOneGenerator (a : NativeCircleAction E Z) (p : Z × ℝ) : E × ℝ :=
  (mfderiv IR IC (fun t : ℝ => (nativeCouplingCylinderAction a).act
    (Circle.exp ((2*Real.pi)*t)) p) 0 : ℝ →L[ℝ] (E × ℝ)) (1 : ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
theorem nativeCouplingPeriodOneGenerator_eq (a : NativeCircleAction E Z) (p : Z × ℝ) :
    nativeCouplingPeriodOneGenerator a p =
      (2*Real.pi : ℝ) • (nativeCouplingCylinderAction a).generator p := by
  let s : ℝ → ℝ := fun t => (2*Real.pi)*t
  let b := nativeCouplingCylinderAction a
  have hs : HasFDerivAt s ((2*Real.pi : ℝ) • ContinuousLinearMap.id ℝ ℝ) (0 : ℝ) :=
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_mul _
  have hs₀ : s 0 = 0 := mul_zero _
  have hc := mfderiv_comp_of_eq ((b.orbitCurve_smooth p 0).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt hs₀
  rw [mfderiv_eq_fderiv,hs.fderiv,hs₀] at hc
  have h := DFunLike.congr_fun hc (1 : ℝ)
  let D : ℝ →L[ℝ] (E × ℝ) := mfderiv IR IC (b.orbitCurve p) 0
  change nativeCouplingPeriodOneGenerator a p = D ((2*Real.pi : ℝ) • (1 : ℝ)) at h
  exact h.trans (D.map_smul (2*Real.pi : ℝ) (1 : ℝ))

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylEval_smul_left (A : Form (E × ℝ) (Z × ℝ) 2)
    (p : Z × ℝ) (c : ℝ) (u v : E × ℝ) :
    Form.eval₂ A p (c • u) v = c * Form.eval₂ A p u v := by
  let T : NativeAlt (E × ℝ) 2 := A p
  have hu : Function.update (![u,v] : Fin 2 → E × ℝ) 0 (c • u) = ![c • u,v] := by
    funext i
    fin_cases i <;> simp
  change T ![c • u,v] = c * T ![u,v]
  have h0 : Function.update (![u,v] : Fin 2 → E × ℝ) 0 u = ![u,v] := by
    funext i
    fin_cases i <;> simp
  rw [← hu,T.map_update_smul,h0,smul_eq_mul]

/-- Frozen p201:b004, with the actual period-one vector field.
The connection in the source is the radian connection divided by
2π, so the contraction is exactly d of the second projection. -/
theorem nativeCouplingCylinder_bookMoment (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (θ : NativeCircleConnection a) (p : Z × ℝ) (v : E × ℝ) :
    Form.eval₂ (nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm)) p
      (nativeCouplingPeriodOneGenerator a p) v =
      Form.eval₁ (nativeFunctionForm (@Prod.snd Z ℝ)).exteriorDerivative p v := by
  rw [nativeCouplingPeriodOneGenerator_eq,cylEval_smul_left,
    nativeCouplingCylinder_contract,nativeFunctionForm_derivative_eval _ cylSnd_smooth,cylSnd_deriv]
  change 2*Real.pi * ((2*Real.pi)⁻¹ * v.2) = v.2
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : (2*Real.pi : ℝ) ≠ 0),one_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem cylAction_deriv_apply (a : NativeCircleAction E Z) (g : Circle) (p : Z × ℝ)
    (v : E × ℝ) :
    (mfderiv IC IC ((nativeCouplingCylinderAction a).act g) p : (E × ℝ) →L[ℝ] (E × ℝ)) v =
      (a.translateD g p.1 v.1,v.2) := by
  have h := mfderiv_prodMap ((a.translate_smooth g p.1).mdifferentiableAt (by simp))
    (mdifferentiableAt_id : MDifferentiableAt IR IR (id : ℝ → ℝ) p.2)
  rw [← modelWithCornersSelf_prod,mfderiv_id] at h
  have H : (mfderiv IC IC ((nativeCouplingCylinderAction a).act g) p :
      (E × ℝ) →L[ℝ] (E × ℝ)) =
    (a.translateD g p.1).prodMap (ContinuousLinearMap.id ℝ ℝ) := h
  rw [H]
  rfl

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem invariance_eval₁ (α : Form E Z 1) (hα : a.Invariant α)
    (g : Circle) (p : Z) (u : E) :
    Form.eval₁ α (a.act g p) (a.translateD g p u) = Form.eval₁ α p u := by
  have H := congrArg (fun A : Form E Z 1 => Form.eval₁ A p u) (hα g)
  change α (a.act g p) (fun i => a.translateD g p (![u] i)) = α p ![u] at H
  have hv : (fun i => a.translateD g p (![u] i)) = ![a.translateD g p u] := by
    funext i
    fin_cases i
    rfl
  rwa [hv] at H

omit [IsManifold 𝓘(ℝ,E) ∞ Z] in
private theorem invariance_eval₂ (A : Form E Z 2) (hA : a.Invariant A)
    (g : Circle) (p : Z) (u v : E) :
    Form.eval₂ A (a.act g p) (a.translateD g p u) (a.translateD g p v) =
      Form.eval₂ A p u v := by
  have H := congrArg (fun C : Form E Z 2 => Form.eval₂ C p u v) (hA g)
  change A (a.act g p) (fun i => a.translateD g p (![u,v] i)) = A p ![u,v] at H
  have hv : (fun i => a.translateD g p (![u,v] i)) =
      ![a.translateD g p u,a.translateD g p v] := by
    funext i
    fin_cases i <;> rfl
  rwa [hv] at H

/-- The p201 cylinder form is invariant under actual circle
translation on its first factor. The base and its two-form are
unchanged, and smooth equivariance makes curvature invariant. -/
theorem nativeCouplingCylinder_invariant (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (α : Form E Z 1) (hα : α.IsSmooth) (hαI : a.Invariant α) :
    (nativeCouplingCylinderAction a).Invariant (nativeCouplingCylinderForm P.proj Ω α) := by
  intro g
  funext p
  apply ContinuousAlternatingMap.ext
  intro V
  let u : E × ℝ := V 0
  let v : E × ℝ := V 1
  let q := (a.act g p.1,p.2)
  let D : (E × ℝ) →L[ℝ] (E × ℝ) := mfderiv IC IC ((nativeCouplingCylinderAction a).act g) p
  have hV : (fun i => D (V i)) = ![D u,D v] := by
    funext i
    fin_cases i <;> rfl
  have hV' : V = ![u,v] := by
    funext i
    fin_cases i <;> rfl
  change (nativeCouplingCylinderForm P.proj Ω α q) (fun i => D (V i)) =
    (nativeCouplingCylinderForm P.proj Ω α p) V
  rw [hV,hV']
  change Form.eval₂ (nativeCouplingCylinderForm P.proj Ω α) q (D u) (D v) =
    Form.eval₂ (nativeCouplingCylinderForm P.proj Ω α) p u v
  have hDu : D u = (a.translateD g p.1 u.1,u.2) := cylAction_deriv_apply a g p u
  have hDv : D v = (a.translateD g p.1 v.1,v.2) := cylAction_deriv_apply a g p v
  rw [hDu,hDv,nativeCouplingCylinder_eval P.proj P.smooth Ω α hα,
    nativeCouplingCylinder_eval P.proj P.smooth Ω α hα]
  have hcurv : a.Invariant α.exteriorDerivative := by
    intro k
    rw [← nativeExteriorDerivative_pullback α hα (a.translate_smooth k),hαI k]
  change Form.eval₂ Ω (P.proj (a.act g p.1))
      (P.projD (a.act g p.1) (a.translateD g p.1 u.1))
      (P.projD (a.act g p.1) (a.translateD g p.1 v.1)) -
    p.2 * Form.eval₂ α.exteriorDerivative (a.act g p.1)
      (a.translateD g p.1 u.1) (a.translateD g p.1 v.1) +
    Form.eval₁ α (a.act g p.1) (a.translateD g p.1 u.1) * v.2 -
    Form.eval₁ α (a.act g p.1) (a.translateD g p.1 v.1) * u.2 = _
  rw [P.projD_translate,P.projD_translate,P.proj_translate,
    invariance_eval₂ α.exteriorDerivative hcurv,
    invariance_eval₁ α hαI,invariance_eval₁ α hαI]
  rfl

/-- Invariance also holds at the exact period-one normalization,
and indeed at every constant rescaling of a given connection. -/
theorem nativeCouplingCylinder_invariant_scaled (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (θ : NativeCircleConnection a) (c : ℝ) :
    (nativeCouplingCylinderAction a).Invariant (nativeCouplingCylinderForm P.proj Ω (c • θ.oneForm)) := by
  apply nativeCouplingCylinder_invariant P Ω _ (nativeFormSmooth_smul c θ.smooth)
  intro g
  have h := congrArg (fun T : Form E Z 1 => c • T) (θ.invariant g)
  convert h using 1
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- The exact period-one identity as an equality of ordinary native
one-forms rather than merely a calculation on a preferred pair. -/
theorem nativeCouplingCylinder_bookMoment_form (P : NativeCircleProjection (F := F) a B)
    (Ω : Form F B 2) (θ : NativeCircleConnection a) :
    (nativeFunctionForm (@Prod.snd Z ℝ)).exteriorDerivative =
      (fun p => (show NativeAlt (E × ℝ) 2 from
        nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm) p).curryLeft
          (nativeCouplingPeriodOneGenerator a p) : Form (E × ℝ) (Z × ℝ) 1) := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : (![v 0] : Fin 1 → E × ℝ) = v := by
    funext i
    fin_cases i
    rfl
  rw [← hv]
  change Form.eval₁ (nativeFunctionForm (@Prod.snd Z ℝ)).exteriorDerivative p (v 0) =
    ((show NativeAlt (E × ℝ) 2 from
        nativeCouplingCylinderForm P.proj Ω ((2*Real.pi : ℝ)⁻¹ • θ.oneForm) p).curryLeft
      (nativeCouplingPeriodOneGenerator a p)) ![v 0]
  rw [curryLeft_apply_apply]
  exact (nativeCouplingCylinder_bookMoment P Ω θ p (v 0)).symm

end Cylinder
end CannasHarness.Smooth.Ch30NativeCouplingMoment

import CannasHarness.CodexAIGCChapter29NativeHirzebruchZeroEquivariance
import CannasHarness.CodexAIGCChapter25NativeHopfCurvature

/-! Exact product symplectic normalization. Each actual projective
factor carries the previously checked quarter-outward-area form;
there is no assumption comparing a separately defined FS form. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice
open CannasHarness.Smooth.Ch11Sphere CannasHarness.Smooth.Ch25Hopf

namespace CannasHarness.Delzant.Ch29Hirzebruch

attribute [local instance] hopfProjectiveTopology hopfProjectiveCharted hopfProjectiveSmooth
local notation "V" => HirzPivotParams
local notation "X" => HopfAffine 1
local notation "CP₁" => HopfProjective 1
local notation "S₃" => ReebUnitSphere 1
local notation "A₃" => ReebSphereAmbient 1
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₕ" => 𝓘(ℝ,HopfAffine 1)
local notation "Iₛ" => 𝓡 3
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)
local notation "I₁" => 𝓘(ℝ,HirzPair)
local instance hirzZeroDimS3 : Fact (Module.finrank ℝ A₃ = 3+1) := ⟨by simp⟩

local instance hirzZeroProductCharted : ChartedSpace V (CP₁ × CP₁) :=
  inferInstanceAs (ChartedSpace (ModelProd X X) (CP₁ × CP₁))

theorem hirzCPProduct_fst_contMDiff : ContMDiff Iₚ Iₕ ∞ (Prod.fst : CP₁ × CP₁ → CP₁) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

theorem hirzCPProduct_snd_contMDiff : ContMDiff Iₚ Iₕ ∞ (Prod.snd : CP₁ × CP₁ → CP₁) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

theorem hirzZeroProduct_smooth_model : ContMDiff Iₚ Iₚ ∞ hirzZeroProductHomeomorph := by
  rw [modelWithCornersSelf_prod]
  exact hirzZeroProductHomeomorph_contMDiff

/-- Exact ordinary product of the two canonical quarter-area
forms on the two already verified projective factors. -/
def hirzZeroProjectiveProductForm : Form V (CP₁ × CP₁) 2 :=
  Form.pullback (E := V) (Prod.fst : CP₁ × CP₁ → CP₁) hopfReducedAreaOnCP +
    Form.pullback (E := V) (Prod.snd : CP₁ × CP₁ → CP₁) hopfReducedAreaOnCP

theorem hirzTwoForms_pullback_add
    {A B M N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace M] [ChartedSpace A M] [TopologicalSpace N] [ChartedSpace B N]
    (f : M → N) (α β : Form B N 2) :
    Form.pullback (E := A) f (α+β) = Form.pullback (E := A) f α + Form.pullback (E := A) f β := by
  funext p
  ext v
  rfl

private theorem hirzZeroAmbientPairing_quarterTurn (x y : A₃) :
    hirzComplexPairing (complexCoordinates 1 x 0) (complexCoordinates 1 y 0) +
      hirzComplexPairing (complexCoordinates 1 x 1) (complexCoordinates 1 y 1) =
      ⟪quarterTurn 1 x,y⟫_ℝ := by
  rw [inner_quarterTurn,Fin.sum_univ_two]
  rfl

private theorem hirzZeroSphereCoordDerivative (f : V → S₃)
    (hf : ContMDiff Iₚ Iₛ ∞ f) (p v : V) :
    mfderiv Iₚ I₁ (fun x ↦ complexCoordinates 1 (f x).val) p v =
      complexCoordinates 1
        (spherePush 1 (f p) (mfderiv Iₚ Iₛ f p v)) := by
  let L : A₃ →L[ℝ] HirzPair := hirzComplexCoordinateEquiv.symm.toContinuousLinearMap
  let e : S₃ → A₃ := Subtype.val
  have he : ContMDiff Iₛ 𝓘(ℝ,A₃) ∞ e := contMDiff_coe_sphere
  have h₁ := mfderiv_comp p ((he.mdifferentiable (by simp)) (f p))
    ((hf.mdifferentiable (by simp)) p)
  have hM : ContMDiff 𝓘(ℝ,A₃) I₁ ∞ L := L.contDiff.contMDiff
  have h₂ := mfderiv_comp p ((hM.mdifferentiable (by simp)) (e (f p)))
    (((he.comp hf).mdifferentiable (by simp)) p)
  have hL : mfderiv 𝓘(ℝ,A₃) I₁ L (e (f p)) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  change mfderiv Iₚ I₁ (⇑L ∘ e ∘ f) p = (mfderiv 𝓘(ℝ,A₃) I₁ L (e (f p))).comp
    (mfderiv Iₚ 𝓘(ℝ,A₃) (e ∘ f) p) at h₂
  rw [hL,h₁] at h₂
  have hF : (fun x ↦ complexCoordinates 1 (f x).val) = L ∘ (e ∘ f) :=
    funext (fun x ↦ (hirzComplexCoordinateEquiv_symm_apply (f x).val).symm)
  rw [hF]
  have h := congrArg (fun D : V →L[ℝ] HirzPair ↦ D v) h₂
  exact h.trans (hirzComplexCoordinateEquiv_symm_apply _)

private theorem hirzZeroSpherePair_eval (f g : V → S₃)
    (hf : ContMDiff Iₚ Iₛ ∞ f) (hg : ContMDiff Iₚ Iₛ ∞ g) (p v w : V) :
    Form.eval₂ (Form.pullback (E := V) (fun u ↦
      (complexCoordinates 1 (f u).val,complexCoordinates 1 (g u).val)) hirzAmbientSymplectic.form)
      p v w =
    Form.eval₂ (Form.pullback (E := V) f (Form.exteriorDerivative (sphereAlpha 1))) p v w +
    Form.eval₂ (Form.pullback (E := V) g (Form.exteriorDerivative (sphereAlpha 1))) p v w := by
  let F : V → HirzPair := fun u ↦ complexCoordinates 1 (f u).val
  let G : V → HirzPair := fun u ↦ complexCoordinates 1 (g u).val
  have hF := ((hirzSphereCoordinates_contMDiff f hf).contDiff.differentiable (by simp)) p
  have hG := ((hirzSphereCoordinates_contMDiff g hg).contDiff.differentiable (by simp)) p
  rw [nativeForm_pullback_eval₂,nativeForm_pullback_eval₂,nativeForm_pullback_eval₂,
    sphereAlpha_extDeriv,sphereAlpha_extDeriv]
  rw [mfderiv_eq_fderiv,hF.fderiv_prodMk hG]
  let fv := mfderiv Iₚ Iₛ f p v
  let fw := mfderiv Iₚ Iₛ f p w
  let gv := mfderiv Iₚ Iₛ g p v
  let gw := mfderiv Iₚ Iₛ g p w
  have hvF : fderiv ℝ F p v = complexCoordinates 1 (spherePush 1 (f p) fv) := by
    have h := hirzZeroSphereCoordDerivative f hf p v
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hwF : fderiv ℝ F p w = complexCoordinates 1 (spherePush 1 (f p) fw) := by
    have h := hirzZeroSphereCoordDerivative f hf p w
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hvG : fderiv ℝ G p v = complexCoordinates 1 (spherePush 1 (g p) gv) := by
    have h := hirzZeroSphereCoordDerivative g hg p v
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hwG : fderiv ℝ G p w = complexCoordinates 1 (spherePush 1 (g p) gw) := by
    have h := hirzZeroSphereCoordDerivative g hg p w
    rw [mfderiv_eq_fderiv] at h
    exact h
  change Form.eval₂ hirzAmbientSymplectic.form (F p,G p)
    (fderiv ℝ F p v,fderiv ℝ G p v) (fderiv ℝ F p w,fderiv ℝ G p w) = _
  refine (hirzAmbientForm_eval (F p,G p) (fderiv ℝ F p v,fderiv ℝ G p v)
    (fderiv ℝ F p w,fderiv ℝ G p w)).trans ?_
  rw [hvF,hwF,hvG,hwG]
  change _ + _ =
    ⟪quarterTurn 1 (spherePush 1 (f p) fv),spherePush 1 (f p) fw⟫_ℝ +
    ⟪quarterTurn 1 (spherePush 1 (g p) gv),spherePush 1 (g p) gw⟫_ℝ
  exact congrArg₂ (·+·) (hirzZeroAmbientPairing_quarterTurn _ _)
    (hirzZeroAmbientPairing_quarterTurn _ _)

private theorem hirzZeroPairOfSpheres_pullback (f g : V → S₃)
    (hf : ContMDiff Iₚ Iₛ ∞ f) (hg : ContMDiff Iₚ Iₛ ∞ g) :
    Form.pullback (E := V) (fun u ↦ (complexCoordinates 1 (f u).val,complexCoordinates 1 (g u).val))
      hirzAmbientSymplectic.form =
      Form.pullback (E := V) f (Form.exteriorDerivative (sphereAlpha 1)) +
      Form.pullback (E := V) g (Form.exteriorDerivative (sphereAlpha 1)) := by
  funext p
  ext v
  have he : ![v 0,v 1] = v := by
    funext i
    fin_cases i <;> rfl
  have h := hirzZeroSpherePair_eval f g hf hg p (v 0) (v 1)
  exact he ▸ h

/-- H₀'s intrinsic reduction is precisely the product of the two
actual quarter-area projective forms. Hence the checked equivariant
diffeomorphism also preserves this exact intrinsic normalization. -/
theorem hirzZeroProduct_pullback_form :
    Form.pullback (E := V) hirzZeroProductHomeomorph hirzZeroProjectiveProductForm =
      hirzIntrinsicReducedForm 0 := by
  apply hirzForms_eq_of_pivot_pullbacks 0
  intro i j
  let s := hirzPivotClass 0 i j
  let f := hirzPivotLevel 0 i j
  let F : V → HirzAmbient := fun u ↦ (f u).val
  let A : V → S₃ := fun u ↦ hopfAffineSection 1 j u.2
  let B : V → S₃ := fun u ↦ hopfAffineSection 1 i u.1
  let p := hopfProjectivization 1
  have hA : ContMDiff Iₚ Iₛ ∞ A := (hopfAffineSection_contMDiff 1 j).comp contDiff_snd.contMDiff
  have hB : ContMDiff Iₚ Iₛ ∞ B := (hopfAffineSection_contMDiff 1 i).comp contDiff_fst.contMDiff
  have hp := (hopfProjectivization_contMDiff 1).mdifferentiable (by simp)
  have hs := (hirzPivotClass_contMDiff 0 i j).mdifferentiable (by simp)
  have hZ := hirzZeroProduct_smooth_model.mdifferentiable (by simp)
  have hu : F = fun u ↦ (complexCoordinates 1 (A u).val,complexCoordinates 1 (B u).val) :=
    funext (fun u ↦ hirzZeroSphereInverse_val (A u,B u))
  have h₁ : (Prod.fst : CP₁ × CP₁ → CP₁) ∘ (hirzZeroProductHomeomorph ∘ s) = p ∘ B := by
    funext u
    change (hirzZeroProductHomeomorph (hirzPivotClass 0 i j u)).1 = p (B u)
    rw [hirzZeroProductHomeomorph_pivot]
    exact (hopfAffineSection_projects 1 i u.1).symm
  have h₂ : (Prod.snd : CP₁ × CP₁ → CP₁) ∘ (hirzZeroProductHomeomorph ∘ s) = p ∘ A := by
    funext u
    change (hirzZeroProductHomeomorph (hirzPivotClass 0 i j u)).2 = p (A u)
    rw [hirzZeroProductHomeomorph_pivot]
    exact (hopfAffineSection_projects 1 j u.2).symm
  have hcomp := hopfForm_pullback_comp s hirzZeroProductHomeomorph hirzZeroProjectiveProductForm hs hZ
  have hfst := hopfForm_pullback_comp (hirzZeroProductHomeomorph ∘ s)
    (Prod.fst : CP₁ × CP₁ → CP₁) hopfReducedAreaOnCP (hZ.comp hs)
      (hirzCPProduct_fst_contMDiff.mdifferentiable (by simp))
  have hsnd := hopfForm_pullback_comp (hirzZeroProductHomeomorph ∘ s)
    (Prod.snd : CP₁ × CP₁ → CP₁) hopfReducedAreaOnCP (hZ.comp hs)
      (hirzCPProduct_snd_contMDiff.mdifferentiable (by simp))
  change Form.pullback (E := V) s (Form.pullback (E := V) hirzZeroProductHomeomorph
    hirzZeroProjectiveProductForm) = Form.pullback (E := V) s (hirzIntrinsicReducedForm 0)
  rw [← hcomp,hirzZeroProjectiveProductForm,hirzTwoForms_pullback_add,← hfst,← hsnd,h₁,h₂,
    hopfForm_pullback_comp B p _ (hB.mdifferentiable (by simp)) hp,
    hopfForm_pullback_comp A p _ (hA.mdifferentiable (by simp)) hp,
    hopfReducedAreaOnCP_pullback]
  have hr := hirzIntrinsic_pullback_levelFamily 0 f (hirzPivotLevel_contMDiff 0 i j)
  change Form.pullback (E := V) s (hirzIntrinsicReducedForm 0) =
    Form.pullback (E := V) F hirzAmbientSymplectic.form at hr
  rw [hr,hu,hirzZeroPairOfSpheres_pullback A B hA hB,add_comm]

end CannasHarness.Delzant.Ch29Hirzebruch

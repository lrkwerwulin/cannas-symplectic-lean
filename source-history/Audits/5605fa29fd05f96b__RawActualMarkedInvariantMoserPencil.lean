import CannasHarness.Chapter28ActualMarkedInvariantMoserField
import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace RawActualMarkedInvariantMoserPencil
open CannasHarness.Smooth CannasHarness.Smooth.Ch30ActualCircleCoupling
open CannasHarness.Smooth.Ch27NativePullback CannasHarness.Smooth.Ch16LocalExteriorCalculus
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualMarkedFlatRelativePrimitive
open CannasHarness.Chapter28ActualMarkedUniformAffinePencil
open CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph
open CannasHarness.Chapter28ActualMarkedInvariantMoserField
open CannasHarness.Chapter29StandardCircleProductManifold

abbrev G := Fin 0→Circle
abbrev D := CircleProductModel (Fin 0)
abbrev Y := ℝ×ℝ
abbrev E0 := D×Y
def U : Opens Y := ⊤
def zeroU : U := ⟨0,trivial⟩
def oneU : U := ⟨(1,0),trivial⟩
abbrev M := G×U
local notation "IG" => 𝓘(ℝ,D)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IE" => 𝓘(ℝ,E0)
local instance gChart : ChartedSpace D G := standardCircleProductChartedSpace (Fin 0)
local instance gLie : LieGroup IG ∞ G := standardCircleProductLieGroup (Fin 0)
local instance mChart : ChartedSpace E0 M := prodChartedSpace D G Y U
local instance mSmooth : IsManifold IE ∞ M := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IG) (I':=IY) (n:=∞) G U

def planeTensor : Y[⋀^Fin 2]→L[ℝ]ℝ where
  toFun v := (v 0).1*(v 1).2-(v 1).1*(v 0).2
  map_update_add' v i x y := by fin_cases i <;> simp <;> ring
  map_update_smul' v i a x := by fin_cases i <;> simp [smul_eq_mul] <;> ring
  map_eq_zero_of_eq' v i j h hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · change v 0=v 1 at h
      rw [h]; ring
    · change v 1=v 0 at h
      rw [h]; ring
    · exact (hne rfl).elim
  cont := ((continuous_fst.comp (continuous_apply 0)).mul (continuous_snd.comp (continuous_apply 1))).sub
    ((continuous_fst.comp (continuous_apply 1)).mul (continuous_snd.comp (continuous_apply 0)))

def planeArea : Form Y Y 2 := fun _↦planeTensor
theorem planeArea_smooth : planeArea.IsSmooth := by
  intro p
  rw [inChart_model]
  exact contDiffOn_const
theorem planeArea_closed : planeArea.IsClosed := by
  intro p y _hy
  rw [inChart_model]
  unfold planeArea extDerivWithin
  rw [fderivWithin_const_apply,←ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  exact map_zero _

def curve (a : ℝ) (x : Y) : Y := (x.1+a*x.1^3,x.2)
def readout (a : ℝ) (p : M) : Y := curve a p.2.val
theorem readout_smooth (a : ℝ) : ContMDiff IE IY ∞ (readout a) := by
  have h : ContDiff ℝ ∞ (curve a) :=
    (contDiff_fst.add (contDiff_const.mul (contDiff_fst.pow 3))).prodMk contDiff_snd
  rw [modelWithCornersSelf_prod]
  exact h.contMDiff.comp (contMDiff_subtype_val.comp contMDiff_snd)

def readoutJet (a : ℝ) (x : Y) : Y→L[ℝ]Y :=
  ((1+3*a*x.1^2)•ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem curve_deriv (a : ℝ) (x : Y) : HasFDerivAt (curve a) (readoutJet a x) x := by
  let P := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Q := ContinuousLinearMap.snd ℝ ℝ ℝ
  let T : Y→L[ℝ]Y := (P+a • ((3 • x.1^2)•P)).prod Q
  have hp := P.hasFDerivAt (x:=x)
  have hq := Q.hasFDerivAt (x:=x)
  have h : HasFDerivAt (curve a) T x := (hp.add ((hp.pow 3).const_mul a)).prodMk hq
  have e : T=readoutJet a x := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · simp only [T,readoutJet,ContinuousLinearMap.prod_apply,add_apply,
        smul_apply,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat]
      ring
    · rfl
  exact e ▸ h

theorem readout_deriv (a : ℝ) (p : M) (u : E0) :
    (show E0→L[ℝ]Y from mfderiv IE IY (readout a) p) u=
      ((1+3*a*p.2.val.1^2)*u.2.1,u.2.2) := by
  let s : M→U := Prod.snd
  let j : U→Y := Subtype.val
  have hs : MDifferentiableAt IE IY s p := by
    rw [modelWithCornersSelf_prod]
    exact mdifferentiableAt_snd
  have hj : MDifferentiableAt IY IY j (s p) :=
    (contMDiff_subtype_val (n:=∞) (I:=IY) (s p)).mdifferentiableAt (by simp)
  have hjD : (mfderiv IY IY j (s p) : Y→L[ℝ]Y)=ContinuousLinearMap.id ℝ Y :=
    actualNativeOpenSubtype_mfderiv U (s p)
  have hsD : (mfderiv IE IY s p : E0→L[ℝ]Y)=ContinuousLinearMap.snd ℝ D Y := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_snd
  have hQ : (mfderiv IE IY (j ∘ s) p : E0→L[ℝ]Y)=ContinuousLinearMap.snd ℝ D Y := by
    calc
      _ = (mfderiv IY IY j (s p) : Y→L[ℝ]Y).comp (mfderiv IE IY s p : E0→L[ℝ]Y) :=
        mfderiv_comp p hj hs
      _ = _ := (congrArg₂ (fun A : Y→L[ℝ]Y↦fun B : E0→L[ℝ]Y↦A.comp B) hjD hsD).trans
        (ContinuousLinearMap.id_comp _)
  have hf := ((curve_deriv a (j (s p))).hasMFDerivAt.comp p (hj.comp p hs).hasMFDerivAt).mfderiv
  let K : E0→L[ℝ]Y := mfderiv IE IY (readout a) p
  have hk : K=(readoutJet a (j (s p))).comp (ContinuousLinearMap.snd ℝ D Y) :=
    hf.trans (congrArg (fun A : E0→L[ℝ]Y↦(readoutJet a (j (s p))).comp A) hQ)
  exact congrArg (fun A : E0→L[ℝ]Y↦A u) hk

def rawForm (a : ℝ) : Form E0 M 2 := Form.pullback (E:=E0) (readout a) planeArea

theorem rawForm_eval (a : ℝ) (p : M) (u v : E0) :
    Form.eval₂ (rawForm a) p u v=(1+3*a*p.2.val.1^2)*(u.2.1*v.2.2-v.2.1*u.2.2) := by
  change Form.eval₂ (Form.pullback (E:=E0) (readout a) planeArea : Form E0 M 2) p u v=_
  rw [actual_native_form_eval₂_pullback,readout_deriv,readout_deriv]
  change ((1+3*a*p.2.val.1^2)*u.2.1)*v.2.2-((1+3*a*p.2.val.1^2)*v.2.1)*u.2.2=_
  ring

def rawSymplectic (a : ℝ) (ha : 0≤a) : SymplecticForm E0 M where
  form := rawForm a
  isSymplectic :=
    ⟨native_pullback_smooth _ (readout_smooth a) planeArea planeArea_smooth,
      native_pullback_closed _ (readout_smooth a) planeArea planeArea_smooth planeArea_closed,
      by
        intro p u hu
        change E0 at u
        have h1 := hu (0,(0,1))
        have h2 := hu (0,(1,0))
        rw [rawForm_eval] at h1 h2
        have hc : 0<1+3*a*p.2.val.1^2 := by positivity
        apply Prod.ext
        · funext k
          exact Fin.elim0 k
        · apply Prod.ext
          · have he := (mul_eq_zero.mp h1).resolve_left (ne_of_gt hc)
            simpa using he
          · have he := (mul_eq_zero.mp h2).resolve_left (ne_of_gt hc)
            simpa using he⟩

def w0 : SymplecticForm E0 M := rawSymplectic 0 le_rfl
def w1 : SymplecticForm E0 M := rawSymplectic 1 (by norm_num)
theorem raw_zero_match (l : G) : w1.form (l,zeroU)=w0.form (l,zeroU) := by
  ext v
  have hv : v=![v 0,v 1] := by funext j; fin_cases j <;> rfl
  rw [hv]
  change Form.eval₂ (rawForm 1) (l,zeroU) (v 0) (v 1)=
    Form.eval₂ (rawForm 0) (l,zeroU) (v 0) (v 1)
  rw [rawForm_eval,rawForm_eval]
  simp [zeroU]

theorem raw_nonzero_difference :
    Form.eval₂ (w1.form-w0.form) ((1:G),oneU) (0,(1,0)) (0,(0,1))=3 := by
  change Form.eval₂ (rawForm 1) ((1:G),oneU) (0,(1,0)) (0,(0,1))-
    Form.eval₂ (rawForm 0) ((1:G),oneU) (0,(1,0)) (0,(0,1))=3
  rw [rawForm_eval,rawForm_eval]
  norm_num [oneU]

theorem raw_pencil_has_native_uniform_region :
    ∃ V : Set U,IsOpen V ∧ zeroU∈V ∧ ∀ t∈Icc (-1:ℝ) 2,∀ l : G,∀ y∈V,
      actualNativeLeftNondegenerate (show E0[⋀^Fin 2]→L[ℝ]ℝ from
        actualNativeCouplingAffine w0.form w1.form t (l,y)) :=
  exists_actualMarkedUniformAffinePencilWindow U zeroU w0.form w1.form
    w0.isSymplectic.1 w1.isSymplectic.1 raw_zero_match (fun l↦w0.isSymplectic.2.2 (l,zeroU))

theorem raw_primitive_relative_exact_and_field_fixed :
    let α := actualMarkedRelativePrimitive U zeroU (w1.form-w0.form)
    let X := actualNativeSignedPencilField w0.form w1.form α
    Form.exteriorDerivative α=w1.form-w0.form ∧ ∀ t : ℝ,X t ((1:G),zeroU)=0 := by
  have h := actualMarkedSignedMoserData U (convex_univ : Convex ℝ (U:Set Y)) zeroU rfl
    w0 w1 raw_zero_match
  exact ⟨h.2.1,fun t↦h.2.2.2.1 t 1⟩

def flip : Y≃L[ℝ]Y := ContinuousLinearEquiv.neg ℝ
def markedReflect : M ≃ₘ⟮IE,IE⟯ M :=
  actualMarkedOpenLinearDiffeomorph (D:=D) U zeroU 1 flip
    (fun _ _↦trivial) (fun _ _↦trivial)

theorem flip_preserves_area : Form.pullback (E:=Y) (F:=Y) flip planeArea=planeArea := by
  funext p
  ext v
  let K : Y→L[ℝ]Y := mfderiv IY IY flip p
  have hK : K=flip.toContinuousLinearMap := flip.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
  change (K (v 0)).1*(K (v 1)).2-(K (v 1)).1*(K (v 0)).2=(v 0).1*(v 1).2-(v 1).1*(v 0).2
  rw [hK]
  change (-(v 0).1)*(-(v 1).2)-(-(v 1).1)*(-(v 0).2)=_
  ring

theorem reflected_forms (a : ℝ) : Form.pullback (E:=E0) (F:=E0) markedReflect (rawForm a)=rawForm a := by
  have hEq : readout a ∘ markedReflect=flip ∘ readout a := by
    funext p
    apply Prod.ext
    · change -p.2.val.1+a*(-p.2.val.1)^3= -(p.2.val.1+a*p.2.val.1^3)
      ring
    · rfl
  funext p
  have h0 := actualNativeForm_pullback_comp_at (⇑markedReflect) (readout a) planeArea p
    (markedReflect.contMDiff.mdifferentiableAt (by simp))
    ((readout_smooth a).mdifferentiableAt (by simp))
  have h1 := actualNativeForm_pullback_comp_at (readout a) (⇑flip) planeArea p
    ((readout_smooth a).mdifferentiableAt (by simp))
    (flip.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
  rw [hEq] at h0
  rw [flip_preserves_area] at h1
  exact h0.symm.trans h1

/-- True nonidentity half-turn on the transverse plane transforms
the actual field at the nonzero point using its actual native derivative. -/
theorem raw_signed_field_reflection :
    let p : M := (1,oneU)
    let α := actualMarkedRelativePrimitive U zeroU (w1.form-w0.form)
    let X := actualNativeSignedPencilField w0.form w1.form α
    let J : E0→L[ℝ]E0 := mfderiv IE IE markedReflect p
    (show E0 from X 1 (markedReflect p))=J (X 1 p) := by
  have hn : actualNativeLeftNondegenerate
      (show E0[⋀^Fin 2]→L[ℝ]ℝ from actualNativeCouplingAffine w0.form w1.form 1 ((1:G),oneU)) := by
    have h : actualNativeCouplingAffine w0.form w1.form 1=w1.form := by
      simp [actualNativeCouplingAffine]
    rw [h]
    exact w1.isSymplectic.2.2 _
  exact actualMarkedSignedMoserField_covariant U (convex_univ : Convex ℝ (U:Set Y)) zeroU rfl w0 w1
    1 flip (fun _ _↦trivial) (fun _ _↦trivial) (reflected_forms 0) (reflected_forms 1) 1 (1,oneU) hn

end RawActualMarkedInvariantMoserPencil

#print axioms CannasHarness.Chapter28ActualMarkedUniformAffinePencil.exists_actualMarkedUniformAffinePencilWindow
#print axioms CannasHarness.Chapter28ActualMarkedUniformAffinePencil.exists_actualMarkedInvariantConvexPencilWindow
#print axioms CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph.actualMarkedOpenLinearDiffeomorph
#print axioms CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph.actualMarkedOpenLinearDiffeomorph_apply
#print axioms CannasHarness.Chapter28ActualMarkedNativeGroupDiffeomorph.actualMarkedOpenLinearDiffeomorph_native_jet_surjective
#print axioms CannasHarness.Chapter28ActualMarkedInvariantMoserField.actual_native_signed_pencil_field_diffeomorph_covariant
#print axioms CannasHarness.Chapter28ActualMarkedInvariantMoserField.actualMarkedSignedMoserData
#print axioms CannasHarness.Chapter28ActualMarkedInvariantMoserField.actualMarkedSignedMoserField_covariant
#print axioms RawActualMarkedInvariantMoserPencil.raw_nonzero_difference
#print axioms RawActualMarkedInvariantMoserPencil.raw_pencil_has_native_uniform_region
#print axioms RawActualMarkedInvariantMoserPencil.raw_primitive_relative_exact_and_field_fixed
#print axioms RawActualMarkedInvariantMoserPencil.raw_signed_field_reflection

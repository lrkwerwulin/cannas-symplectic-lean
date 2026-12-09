import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualAmbient
import CannasHarness.CodexAIGCChapter29NativeHirzebruchUniversalReducedPullback

/-! Genuine residual symplectic action on the installed original
quotient. Also build the correctly signed and scaled native
covector moment candidate from the old printed coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology
open CannasHarness.Smooth CannasHarness.Smooth.Ch24FiniteSlice

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "V" => HirzPivotParams
local notation "Iₚ" => 𝓘(ℝ,HirzPivotParams)
local notation "Iₜ" => 𝓘(ℝ,HirzLieModel)
local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)

theorem hirzPivotDerivative_right (n : ℕ) (i j : Fin 2) (q : HirzQuotient n)
    (hq : q ∈ (hirzPivotChart n i j).source) :
    (show V →L[ℝ] V from mfderiv Iₚ Iₚ (hirzPivotClass n i j) (hirzPivotChart n i j q)).comp
      (mfderiv Iₚ Iₚ (hirzPivotChart n i j) q) = ContinuousLinearMap.id ℝ V := by
  let e := hirzPivotChart n i j
  let f := hirzPivotClass n i j
  have he := ((hirzPivotChart_contMDiffOn n i j _ hq).contMDiffAt
    (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hf := ((hirzPivotClass_contMDiff n i j).mdifferentiable (by simp)) (e q)
  have h : f ∘ e =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hq] with p hp
    have hh := e.left_inv hp
    change (hirzPivotChart n i j).symm (e p) = p at hh
    rw [hirzPivotChart_symm] at hh
    exact hh
  have hd := h.mfderiv_eq (I := Iₚ) (I' := Iₚ)
  rw [mfderiv_comp q hf he,mfderiv_id] at hd
  exact hd

theorem hirzForms_eq_of_pivot_pullbacks (n : ℕ) (a b : Form V (HirzQuotient n) 2)
    (h : ∀ i j, Form.pullback (E := V) (hirzPivotClass n i j) a =
      Form.pullback (E := V) (hirzPivotClass n i j) b) :
    a = b := by
  funext q
  obtain ⟨⟨i,j⟩,hq⟩ := hirzPivotCharts_cover n q
  let e := hirzPivotChart n i j
  let s := hirzPivotClass n i j
  let p := e q
  have hp : s p = q := by
    have hq' := e.left_inv hq
    change (hirzPivotChart n i j).symm p = q at hq'
    rw [hirzPivotChart_symm] at hq'
    exact hq'
  let D : V →L[ℝ] V := mfderiv Iₚ Iₚ s p
  let L : V →L[ℝ] V := mfderiv Iₚ Iₚ e q
  have hR : D.comp L = ContinuousLinearMap.id ℝ V := hirzPivotDerivative_right n i j q hq
  let A : HirzQuotient n → V [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ a x
  let B : HirzQuotient n → V [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ b x
  have hP := congrFun (h i j) p
  change (A (s p)).compContinuousLinearMap D = (B (s p)).compContinuousLinearMap D at hP
  rw [hp] at hP
  have heq := congrArg (fun w : V [⋀^Fin 2]→L[ℝ] ℝ ↦ w.compContinuousLinearMap L) hP
  change A q = B q
  calc
    _ = (A q).compContinuousLinearMap (D.comp L) := by rw [hR]; ext w; rfl
    _ = ((A q).compContinuousLinearMap D).compContinuousLinearMap L := by ext w; rfl
    _ = ((B q).compContinuousLinearMap D).compContinuousLinearMap L := heq
    _ = (B q).compContinuousLinearMap (D.comp L) := by ext w; rfl
    _ = _ := by rw [hR]; ext w; rfl

theorem hirzPullback_comp_through_quotient (n : ℕ) (f : V → HirzQuotient n)
    (g : HirzQuotient n → HirzQuotient n) (a : Form V (HirzQuotient n) 2) (p : V)
    (hf : MDifferentiableAt Iₚ Iₚ f p) (hg : MDifferentiableAt Iₚ Iₚ g (f p)) :
    Form.pullback (E := V) (g ∘ f) a p =
      Form.pullback (E := V) f (Form.pullback (E := V) g a) p := by
  have h := mfderiv_comp p hg hf
  unfold Form.pullback
  rw [h]
  ext w
  rfl

/-- Fixed residual elements preserve the actual intrinsic
symplectic form, using its pullback characterization on the
genuine upstairs representatives of every quotient pivot. -/
theorem hirzResidualNativeAction_symplectic (n : ℕ) :
    (hirzResidualNativeAction n).IsSymplectic (hirzIntrinsicReducedSymplectic n) := by
  intro g
  change Form.pullback (E := V) (hirzResidualAction n g) (hirzIntrinsicReducedForm n) =
    hirzIntrinsicReducedForm n
  apply hirzForms_eq_of_pivot_pullbacks n
  intro i j
  funext p
  let a := hirzIntrinsicReducedForm n
  let s := hirzPivotClass n i j
  let f := hirzPivotLevel n i j
  let F : V → HirzAmbient := fun x ↦ (f x).val
  let R := hirzResidualAction n g
  let L := hirzResidualScale g
  let f' : V → HirzLevel n := fun u ↦ hirzResidualLevel n g (f u)
  have hs := ((hirzPivotClass_contMDiff n i j).mdifferentiable (by simp)) p
  have hR : ContMDiff Iₚ Iₚ ∞ R := (hirzResidualAction_contMDiff n).comp
    (contMDiff_const.prodMk contMDiff_id)
  have hf : ContMDiff Iₚ Iₐ ∞ F := hirzPivotLevel_contMDiff n i j
  have hL := hirzResidualFixed_contMDiff g
  have hF' : ContMDiff Iₚ Iₐ ∞ (fun u ↦ (f' u).val) := hL.comp hf
  calc
    _ = Form.pullback (E := V) (R ∘ s) a p :=
      (hirzPullback_comp_through_quotient n s R a p hs
        ((hR.mdifferentiable (by simp)) (s p))).symm
    _ = Form.pullback (E := V) (L ∘ F) hirzAmbientSymplectic.form p :=
      congrFun (hirzIntrinsic_pullback_levelFamily n f' hF') p
    _ = Form.pullback (E := V) F (Form.pullback (E := HirzAmbient) L hirzAmbientSymplectic.form) p :=
      nativeForm_pullback_comp_at F L _ p ((hf.mdifferentiable (by simp)) p)
        ((hL.mdifferentiable (by simp)) (F p))
    _ = Form.pullback (E := V) F hirzAmbientSymplectic.form p := by
      rw [hirzResidualAmbient_pullback g]
    _ = _ := (congrFun (hirzIntrinsic_pullback_levelFamily n f hf) p).symm

/-- Canonical signed scale dictated by dμ = ι_Xω and the actual
positive-angle coordinate rotations. -/
def hirzResidualMoment (n : ℕ) (q : HirzQuotient n) : HirzLieDual :=
  hirzLieCovectorCLM ((-1/2:ℝ) • hirzQuotientMoment n q)

theorem hirzResidualMoment_contMDiff (n : ℕ) :
    ContMDiff Iₚ 𝓘(ℝ,HirzLieDual) ∞ (hirzResidualMoment n) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (-1/2:ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have h := (hirzLieCovectorCLM.comp L).contDiff.contMDiff.comp (hirzQuotientMoment_contMDiff n)
  exact h

theorem hirzResidualMoment_class_component (n : ℕ) (a b : ℝ) (z : HirzLevel n) :
    hirzResidualMoment n (hirzClass n z) (hirzTorusAngleEquiv (a,b)) =
      hirzResidualAmbientComponent a b z.val := by
  unfold hirzResidualMoment hirzResidualAmbientComponent
  rw [hirzLieCovector_angle]
  change (-1/2:ℝ)*(Complex.normSq (z.val.2 0))*a +
    (-1/2:ℝ)*(Complex.normSq (z.val.1 0))*b =
      (-1/2:ℝ)*(a*Complex.normSq (z.val.2 0)+b*Complex.normSq (z.val.1 0))
  ring

theorem hirzResidualMoment_invariant (n : ℕ) (g : HirzTorus) (q : HirzQuotient n) :
    hirzResidualMoment n (hirzResidualAction n g q) = hirzResidualMoment n q := by
  unfold hirzResidualMoment
  rw [hirzQuotientMoment_residual_invariant]

end CannasHarness.Delzant.Ch29Hirzebruch

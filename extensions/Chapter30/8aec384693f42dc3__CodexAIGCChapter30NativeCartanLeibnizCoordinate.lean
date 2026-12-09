import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalCurvature
import CannasHarness.CodexAIGCChapter30NativeDeRhamDifferential

/-! A coordinate proof of the genuine one-form wedge Leibniz rule. The
calculation uses the pinned double-alternation formula on actual continuous
alternating tensors, rather than any postulated graded differential. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1700000

noncomputable section

open scoped ContDiff
open ContinuousAlternatingMap ContinuousLinearMap

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual one-form covector, as a continuous linear operation. -/
def nativeOneCovector : NativeAlt E 1 →L[ℝ] E →L[ℝ] ℝ :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.symm.toContinuousLinearMap

theorem nativeOneCovector_apply (α : NativeAlt E 1) (u : E) : nativeOneCovector α u = α ![u] := by
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun B : NativeAlt E 1 => B ![u]) (e.apply_symm_apply α)

def nativeOneTensor : (E →L[ℝ] ℝ) →L[ℝ] NativeAlt E 1 :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap

theorem nativeOneTensor_covector (α : NativeAlt E 1) : nativeOneTensor (nativeOneCovector α) = α := by
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact e.apply_symm_apply α

abbrev NativeBilinAlt (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E →L[ℝ] E →L[ℝ] NativeAlt E k

/-- Twice alternate a genuine bilinear map with alternating tensor values. -/
def doubleAlt (k : ℕ) : NativeBilinAlt E k →L[ℝ] NativeAlt E (k+2) :=
  (alternatizeUncurryFinCLM ℝ E ℝ).comp
    ((alternatizeUncurryFinCLM (n := k) ℝ E ℝ).postcomp E)

theorem doubleAlt_apply {k : ℕ} (f : NativeBilinAlt E k) :
    doubleAlt k f = alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℝ ∘L f) := rfl

theorem doubleAlt_flip {k : ℕ} (f : NativeBilinAlt E k) :
    doubleAlt k f.flip = -doubleAlt k f := by
  ext v
  rw [doubleAlt_apply, ContinuousAlternatingMap.neg_apply, doubleAlt_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply]
  simp only [ContinuousLinearMap.flip_apply, ← Finset.sum_neg_distrib, ← smul_neg, neg_sub]

theorem coordinate_d_one_eval (C : E → E →L[ℝ] ℝ) {x : E} (hC : DifferentiableAt ℝ C x)
    (u v : E) :
    extDeriv (fun y => nativeOneTensor (C y)) x ![u,v] =
      fderiv ℝ C x u v - fderiv ℝ C x v u := by
  have hd : DifferentiableAt ℝ (fun y => nativeOneTensor (C y)) x :=
    nativeOneTensor.differentiableAt.comp x hC
  have he : fderiv ℝ (fun y => nativeOneTensor (C y)) x =
      nativeOneTensor.comp (fderiv ℝ C x) :=
    (nativeOneTensor.hasFDerivAt.comp x hC.hasFDerivAt).fderiv
  rw [extDeriv, he, alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : (0 : Fin 2).removeNth (![u,v] : Fin 2 → E) = ![v] := by
    funext i; have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
  have h1 : (1 : Fin 2).removeNth (![u,v] : Fin 2 → E) = ![u] := by
    funext i; have hi : i = 0 := Subsingleton.elim _ _; subst i; rfl
  rw [h0,h1]
  change (-1 : ℤ)^0 • fderiv ℝ C x u v + (-1 : ℤ)^1 • fderiv ℝ C x v u = _
  simp [sub_eq_add_neg]

theorem wedgeTwo_doubleAlt {k : ℕ} (Ω : NativeAlt E 2) (β : NativeAlt E k) :
    wedgeTwo Ω β = (1/2 : ℝ) • doubleAlt k
      (((smulRightL ℝ E (NativeAlt E k)).flip β).comp (nativeOneCovector.comp Ω.curryLeft)) := rfl

/-- The actual smooth coefficient variation of the wedge by a one-form. -/
theorem coordinateWedgeCovector_smoothAt {k : ℕ} {C : E → E →L[ℝ] ℝ}
    {β : E → NativeAlt E k} {x : E}
    (hC : ContDiffAt ℝ ∞ C x) (hβ : ContDiffAt ℝ ∞ β x) :
    ContDiffAt ℝ ∞ (fun y => wedgeCovector (C y) (β y)) x := by
  let L := smulRightL ℝ E (NativeAlt E k)
  have H : ContDiffAt ℝ ∞ (fun y => L (C y) (β y)) x :=
    (L.contDiff.contDiffAt.comp x hC).clm_apply hβ
  exact (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.contDiffAt.comp x H

/-- The literal coordinate Leibniz identity with the native normalized wedge. -/
theorem coordinateWedgeCovector_leibniz {k : ℕ} {C : E → E →L[ℝ] ℝ}
    {β : E → NativeAlt E k} {x : E}
    (hC : DifferentiableAt ℝ C x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y => wedgeCovector (C y) (β y)) x =
      wedgeTwo (extDeriv (fun y => nativeOneTensor (C y)) x) (β x) -
        wedgeCovector (C x) (extDeriv β x) := by
  let L := smulRightL ℝ E (NativeAlt E k)
  let Y : NativeBilinAlt E k := (L.flip (β x)).comp (fderiv ℝ C x)
  let Z : NativeBilinAlt E k := (L (C x)).comp (fderiv ℝ β x)
  let U : E → E →L[ℝ] NativeAlt E k := fun y => L (C y) (β y)
  let alt := alternatizeUncurryFinCLM (n := k) ℝ E ℝ
  have hU : HasFDerivAt U (Z + Y) x := by
    have h := (L.hasFDerivAt.comp x hC.hasFDerivAt).clm_apply hβ.hasFDerivAt
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    rfl
  have hD : extDeriv (fun y => wedgeCovector (C y) (β y)) x = doubleAlt k (Z+Y) := by
    have h := (alt.hasFDerivAt.comp x hU).fderiv
    change alternatizeUncurryFin (fderiv ℝ (alt ∘ U) x) = _
    rw [h]
    rfl
  have hY : (((L.flip (β x)).comp (nativeOneCovector.comp
      (extDeriv (fun y => nativeOneTensor (C y)) x).curryLeft))) = Y - Y.flip := by
    ext1 u
    ext1 v
    change (nativeOneCovector ((extDeriv (fun y => nativeOneTensor (C y)) x).curryLeft u) v) • β x =
      (fderiv ℝ C x u v) • β x - (fderiv ℝ C x v u) • β x
    rw [nativeOneCovector_apply, curryLeft_apply_apply]
    change extDeriv (fun y => nativeOneTensor (C y)) x ![u,v] • β x = _
    rw [coordinate_d_one_eval C hC u v, sub_smul]
  have hY2 : wedgeTwo (extDeriv (fun y => nativeOneTensor (C y)) x) (β x) = doubleAlt k Y := by
    rw [wedgeTwo_doubleAlt, hY, map_sub, doubleAlt_flip, sub_neg_eq_add, ← two_smul ℝ,
      smul_smul]
    norm_num
  have hZ : doubleAlt k Z.flip = wedgeCovector (C x) (extDeriv β x) := by
    rw [doubleAlt_apply]
    change alternatizeUncurryFin (alt ∘L Z.flip) =
      alternatizeUncurryFin ((C x).smulRight (extDeriv β x))
    congr 1
    ext1 u
    have he : Z.flip u = (C x u) • fderiv ℝ β x := by
      ext1 v
      rfl
    change alt (Z.flip u) = (C x u) • extDeriv β x
    rw [he, map_smul]
    rfl
  rw [hD, hY2, ← hZ, doubleAlt_flip, map_add, sub_neg_eq_add]
  exact add_comm _ _

/-- The coefficient wedge by a smooth two-form is also genuinely smooth. -/
theorem coordinateWedgeTwo_smoothAt {k : ℕ} {A : E → NativeAlt E 2}
    {β : E → NativeAlt E k} {x : E}
    (hA : ContDiffAt ℝ ∞ A x) (hβ : ContDiffAt ℝ ∞ β x) :
    ContDiffAt ℝ ∞ (fun y => wedgeTwo (A y) (β y)) x := by
  let C : (E →L[ℝ] NativeAlt E 1) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    nativeOneCovector.postcomp E
  let cur : NativeAlt E 2 →L[ℝ] E →L[ℝ] NativeAlt E 1 := curryLeftLI.toContinuousLinearMap
  let L := (smulRightL ℝ E (NativeAlt E k)).flip
  have hCl := (C.comp cur).contDiff.contDiffAt.comp x hA
  have hL := L.contDiff.contDiffAt.comp x hβ
  have hCL := hL.clm_comp hCl
  have he : (fun y => wedgeTwo (A y) (β y)) =
      (fun y => (1/2 : ℝ) • doubleAlt k
        ((L (β y)).comp ((C.comp cur) (A y)))) := by
    funext y
    rw [wedgeTwo_doubleAlt]
    rfl
  rw [he]
  exact ((doubleAlt k).contDiff.contDiffAt.comp x hCL).const_smul (1/2 : ℝ)

end CannasHarness.Smooth.Ch30CartanPrincipal

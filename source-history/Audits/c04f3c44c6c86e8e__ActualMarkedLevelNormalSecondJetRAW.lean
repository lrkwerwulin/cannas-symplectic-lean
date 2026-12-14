import CannasHarness.Chapter30MarkedActualLevelNormalSecondJet
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter Function
open scoped ContDiff Topology

namespace LiteralCurvedLevel

private abbrev M := ℝ × ℝ
private abbrev X := ℝ × M
private def q : X := 0
private def xL : X →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ M
private def yL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ M)
private def μ (z : X) : ℝ := z.1+z.2.1*z.2.1
private def n (ε : ℝ) : X := (1,(0,ε))

private def A (ε : ℝ) : X ≃ₜ X where
  toFun z := (μ z,(z.2.1,z.2.2+ε*(z.2.1*z.2.1)))
  invFun z := (z.1-z.2.1*z.2.1,(z.2.1,z.2.2-ε*(z.2.1*z.2.1)))
  left_inv z := by
    apply Prod.ext
    · dsimp [μ]; ring
    · apply Prod.ext
      · rfl
      · dsimp; ring
  right_inv z := by
    apply Prod.ext
    · dsimp [μ]; ring
    · apply Prod.ext
      · rfl
      · dsimp; ring
  continuous_toFun := ((continuous_fst : Continuous fun z : X => z.1).add
    ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add
          (continuous_const.mul ((continuous_fst.comp continuous_snd).mul
            (continuous_fst.comp continuous_snd)))))
  continuous_invFun := ((continuous_fst : Continuous fun z : X => z.1).sub
    ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub
          (continuous_const.mul ((continuous_fst.comp continuous_snd).mul
            (continuous_fst.comp continuous_snd)))))

private def e : OpenPartialHomeomorph X X := (Homeomorph.refl X).toOpenPartialHomeomorph
private def a (ε : ℝ) : OpenPartialHomeomorph X X := (A ε).toOpenPartialHomeomorph

private theorem C (ε : ℝ) : MarkedActualMomentOverlapPair e μ μ 0 (a ε) (a ε) := by
  have hx : ContDiff ℝ ∞ (fun z : X => z.1) := contDiff_fst
  have hy : ContDiff ℝ ∞ (fun z : X => z.2.1) := contDiff_fst.comp contDiff_snd
  have hz : ContDiff ℝ ∞ (fun z : X => z.2.2) := contDiff_snd.comp contDiff_snd
  have H := hy.mul hy
  have hh : ContDiff ℝ ∞ (fun z : X => ε*(z.2.1*z.2.1)) := contDiff_const.mul H
  have hA : ContDiff ℝ ∞ (a ε) :=
    (hx.add H).prodMk (hy.prodMk (hz.add hh))
  have hI : ContDiff ℝ ∞ (a ε).symm :=
    (hx.sub H).prodMk (hy.prodMk (hz.sub hh))
  have hm (z : X) : μ z = 0+(a ε z).1 := (zero_add (μ z)).symm
  exact ⟨fun _ _ => mem_univ _,by change (univ : Set X) = id '' univ; rw [image_id],
    rfl,hA.contDiffOn,hI.contDiffOn,hA.contDiffOn,hI.contDiffOn,
    fun z _ => hm z,fun z _ => hm z,fun _ _ => rfl,rfl⟩

private theorem hq (ε : ℝ) : q ∈ (a ε).source := mem_univ _

private theorem square_at_zero :
    HasFDerivAt (fun z : X => yL z*yL z) (0 : X →L[ℝ] ℝ) q := by
  have h : HasFDerivAt (fun z : X => yL z*yL z)
      (yL q • yL+yL q • yL) q :=
    (yL.hasFDerivAt (x := q)).mul yL.hasFDerivAt
  have hq0 : yL q = 0 := map_zero yL
  rw [hq0,zero_smul,add_zero] at h
  exact h

private abbrev D := fderiv ℝ μ q
private abbrev Kq := D.toLinearMap.ker

private theorem D_eq : D = xL := by
  have h : HasFDerivAt μ (xL+0) q := (xL.hasFDerivAt (x := q)).add square_at_zero
  simpa only [add_zero] using h.fderiv

private theorem a_zero (ε : ℝ) : a ε q = 0 := by
  apply Prod.ext
  · change (0:ℝ)+0*0 = 0
    ring
  · apply Prod.ext
    · rfl
    · change (0:ℝ)+ε*(0*0) = 0
      ring

private theorem a_jet (ε : ℝ) : fderiv ℝ (a ε) q = ContinuousLinearMap.id ℝ X := by
  have h := (hasFDerivAt_id q).add (square_at_zero.smul_const (n ε))
  have hc : (a ε : X → X) =ᶠ[𝓝 q] (fun z : X => z+(yL z*yL z) • n ε) := by
    apply Eventually.of_forall
    intro z
    apply Prod.ext
    · change z.1+z.2.1*z.2.1 = z.1+(z.2.1*z.2.1)*1
      ring
    · apply Prod.ext
      · change z.2.1 = z.2.1+(z.2.1*z.2.1)*0
        ring
      · change z.2.2+ε*(z.2.1*z.2.1) = z.2.2+(z.2.1*z.2.1)*ε
        ring
  simpa only [ContinuousLinearMap.zero_smulRight,add_zero] using
    (h.congr_of_eventuallyEq hc).fderiv

private theorem rebase_inverse_value (ε : ℝ) (k : Kq) :
    (markedActualChartKernelRebase (C ε) (hq ε)).symm k = (k : X).2 := by
  change (fderiv ℝ (a ε) q (k : X)).2 = _
  exact congrArg (fun J : X →L[ℝ] X => (J (k : X)).2) (a_jet ε)

private def d : Kq :=
  ⟨(0,(1,0)), by
    change D (0,(1,0)) = 0
    exact (congrArg (fun L : X →L[ℝ] ℝ => L (0,(1,0))) D_eq).trans rfl⟩

private abbrev j : Kq →L[ℝ] X := D.toLinearMap.ker.subtypeL
private abbrev p : Kq →L[ℝ] ℝ := yL.comp j
private abbrev Γ (ε : ℝ) := markedActualNativeLevelDecode (C ε) (hq ε)

private theorem p_d : p d = 1 := rfl

private theorem decode_formula (ε : ℝ) (k : Kq) :
    Γ ε k = j k + (-(p k*p k)) • n ε := by
  change (markedActualPostcomposeChart (a ε)
    (markedActualCenteredProductHomeomorph (markedActualChartKernelRebase (C ε) (hq ε))
      (a ε q))).symm (0,k) = _
  rw [marked_actual_postcompose_chart_inverse_value,marked_actual_centered_product_inverse_value,
    rebase_inverse_value,a_zero]
  change (a ε).symm ((0:ℝ)+0,(k : X).2+0) = _
  rw [add_zero,add_zero]
  have hk : (k : X).1 = 0 := by
    have h := k.property
    change D (k : X) = 0 at h
    rw [D_eq] at h
    exact h
  apply Prod.ext
  · change (0:ℝ)-(k : X).2.1*(k : X).2.1 =
      (k : X).1+(-((k : X).2.1*(k : X).2.1))*1
    rw [hk]
    ring
  · apply Prod.ext
    · change (k : X).2.1 = (k : X).2.1+(-((k : X).2.1*(k : X).2.1))*0
      ring
    · change (k : X).2.2-ε*((k : X).2.1*(k : X).2.1) =
        (k : X).2.2+(-((k : X).2.1*(k : X).2.1))*ε
      ring

private theorem decode_derivative_eval (ε : ℝ) (u : Kq) :
    fderiv ℝ (Γ ε) u d = j d + (-(p u+p u)) • n ε := by
  have hs := ((p.hasFDerivAt (x := u)).mul p.hasFDerivAt).neg
  have hv := (j.hasFDerivAt (x := u)).add (hs.smul_const (n ε))
  have hh := (hv.congr_of_eventuallyEq (Eventually.of_forall (decode_formula ε))).fderiv
  rw [hh]
  change j d + (-(p u*p d + p u*p d)) • n ε = _
  rw [p_d,mul_one]

private theorem decode_acceleration (ε : ℝ) :
    markedAffineSecondJet (Γ ε) 0 d d = (-2:ℝ) • n ε := by
  have hG := marked_actual_native_level_decode_germ (C ε) (hq ε)
  have ha := (marked_affine_derivative_hasFDerivAt hG.smoothAt).clm_apply
    (hasFDerivAt_const d (0 : Kq))
  have ha' := ha.congr_of_eventuallyEq
    (Eventually.of_forall fun u => (decode_derivative_eval ε u).symm)
  have h₂ := ((p.hasFDerivAt (x := (0 : Kq))).add p.hasFDerivAt).neg
  have hb := (hasFDerivAt_const (j d) (0 : Kq)).add (h₂.smul_const (n ε))
  have D₂ := ha'.fderiv.symm.trans hb.fderiv
  have H := congrArg (fun L : Kq →L[ℝ] X => L d) D₂
  rw [ContinuousLinearMap.comp_zero,zero_add,zero_add] at H
  change markedAffineSecondJet (Γ ε) 0 d d = (-(p d+p d)) • n ε at H
  rw [p_d] at H
  norm_num at H ⊢
  exact H

/-- The genuine chart decoders have unequal physical accelerations. -/
theorem audit_actual_curved_level_accelerations :
    markedAffineSecondJet (Γ 0) 0 d d = (-2,(0,0)) ∧
    markedAffineSecondJet (Γ 1) 0 d d = (-2,(0,-2)) ∧
    markedAffineSecondJet (Γ 0) 0 d d ≠ markedAffineSecondJet (Γ 1) 0 d d := by
  have h₀ : markedAffineSecondJet (Γ 0) 0 d d = (-2,(0,0)) := by
    rw [decode_acceleration]
    apply Prod.ext
    · norm_num [n]
    · apply Prod.ext <;> norm_num [n]
  have h₁ : markedAffineSecondJet (Γ 1) 0 d d = (-2,(0,-2)) := by
    rw [decode_acceleration]
    apply Prod.ext
    · norm_num [n]
    · apply Prod.ext <;> norm_num [n]
  refine ⟨h₀,h₁,?_⟩
  rw [h₀,h₁]
  intro h
  have hh := congrArg (fun z : X => z.2.2) h
  norm_num at hh

/-- On those same actual charts, the class is equal in the literal
moment derivative quotient and has nonzero normal value. -/
theorem audit_actual_curved_level_common_normal :
    let U := markedAffineSecondJet (Γ 0) 0 d d
    let V := markedAffineSecondJet (Γ 1) 0 d d
    D.toLinearMap.ker.mkQ U = D.toLinearMap.ker.mkQ V ∧
    markedMomentNormalMap D (D.toLinearMap.ker.mkQ U) = (-2 : ℝ) := by
  obtain ⟨_,h,_⟩ := marked_actual_native_chart_choice_normal_acceleration (C 0) (C 1)
    (hq 0) (hq 1) d d
  refine ⟨h,?_⟩
  rw [marked_moment_normal_map_value,audit_actual_curved_level_accelerations.1,D_eq]
  rfl

end LiteralCurvedLevel
#print axioms marked_affine_derivative_hasFDerivAt
#print axioms marked_affine_second_chain
#print axioms marked_affine_second_of_constant_germ
#print axioms marked_actual_normalized_level_decode_germ
#print axioms marked_actual_native_level_decode_germ
#print axioms marked_moment_normal_map_value
#print axioms marked_moment_normal_map_injective
#print axioms markedMomentNormalEquiv
#print axioms marked_actual_level_germ_normal_acceleration
#print axioms marked_actual_native_chart_choice_normal_acceleration
#print axioms LiteralCurvedLevel.audit_actual_curved_level_accelerations
#print axioms LiteralCurvedLevel.audit_actual_curved_level_common_normal

end Cannas.ActualCoisotropicAffine

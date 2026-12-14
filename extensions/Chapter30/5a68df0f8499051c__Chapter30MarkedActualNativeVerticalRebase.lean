import CannasHarness.Chapter30MarkedActualMomentRightSplit

/-! The old vertical coordinates are transported to the literal
kernel of the original moment derivative at the new point. The
affine change uses this actual continuous linear equivalence,
not just a translation in the old model. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Topology

section Vertical
variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- Restrict the actual inverse Jacobian to its old vertical factors.
The inverse is the second component of the actual forward Jacobian
on the literal new kernel. -/
def markedActualNativeVerticalEquiv
    (D : V →L[ℝ] F) (J : V →L[ℝ] (F × K)) (I : (F × K) →L[ℝ] V)
    (h : MarkedActualProductChartJet D J I) : K ≃L[ℝ] D.toLinearMap.ker := by
  let L : K →L[ℝ] V := I.comp (ContinuousLinearMap.inr ℝ F K)
  have hL (k : K) : L k ∈ D.toLinearMap.ker :=
    congrArg (fun B : (F × K) →L[ℝ] F => B (0,k)) h.momentOnInverse
  let A := L.codRestrict D.toLinearMap.ker hL
  let B := (ContinuousLinearMap.snd ℝ F K).comp (J.comp D.toLinearMap.ker.subtypeL)
  have hi : LeftInverse B A := fun k =>
    congrArg Prod.snd
      (congrArg (fun M : (F × K) →L[ℝ] (F × K) => M (0,k)) h.forwardAfterInverse)
  have hj : RightInverse B A := by
    intro z
    apply Subtype.ext
    change I (0,(J (z : V)).2) = (z : V)
    have h0 : (J (z : V)).1 = 0 :=
      (congrArg (fun T : V →L[ℝ] F => T (z : V)) h.momentOnForward).symm.trans z.property
    have hz : (0,(J (z : V)).2) = J (z : V) := Prod.ext h0.symm rfl
    rw [hz]
    exact congrArg (fun T : V →L[ℝ] V => T (z : V)) h.inverseAfterForward
  exact ContinuousLinearEquiv.equivOfInverse A B hi hj

theorem marked_actual_native_vertical_equiv_value
    (D : V →L[ℝ] F) (J : V →L[ℝ] (F × K)) (I : (F × K) →L[ℝ] V)
    (h : MarkedActualProductChartJet D J I) (k : K) :
    (markedActualNativeVerticalEquiv D J I h k : V) = I (0,k) :=
  rfl

theorem marked_actual_native_vertical_equiv_inverse_value
    (D : V →L[ℝ] F) (J : V →L[ℝ] (F × K)) (I : (F × K) →L[ℝ] V)
    (h : MarkedActualProductChartJet D J I) (v : D.toLinearMap.ker) :
    (markedActualNativeVerticalEquiv D J I h).symm v = (J (v : V)).2 :=
  rfl

end Vertical

section Affine
variable {F K L : Type} [NormedAddCommGroup F]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]

/-- Fix the physical translation center in the old coordinates and
transport only the vertical displacement by the true kernel map. -/
def markedActualCenteredProductHomeomorph (Q : K ≃L[ℝ] L) (c : F × K) :
    (F × K) ≃ₜ (F × L) where
  toFun z := (z.1-c.1,Q (z.2-c.2))
  invFun z := (z.1+c.1,Q.symm z.2+c.2)
  left_inv z := by
    apply Prod.ext
    · exact sub_add_cancel z.1 c.1
    · change Q.symm (Q (z.2-c.2))+c.2 = z.2
      rw [Q.symm_apply_apply,sub_add_cancel]
  right_inv z := by
    apply Prod.ext
    · exact add_sub_cancel_right z.1 c.1
    · change Q (Q.symm z.2+c.2-c.2) = z.2
      rw [add_sub_cancel_right,Q.apply_symm_apply]
  continuous_toFun :=
    (continuous_fst.sub continuous_const).prodMk (Q.continuous.comp (continuous_snd.sub continuous_const))
  continuous_invFun :=
    (continuous_fst.add continuous_const).prodMk ((Q.symm.continuous.comp continuous_snd).add continuous_const)

theorem marked_actual_centered_product_value
    (Q : K ≃L[ℝ] L) (c z : F × K) :
    markedActualCenteredProductHomeomorph Q c z = (z.1-c.1,Q (z.2-c.2)) :=
  rfl

theorem marked_actual_centered_product_inverse_value
    (Q : K ≃L[ℝ] L) (c : F × K) (z : F × L) :
    (markedActualCenteredProductHomeomorph Q c).symm z = (z.1+c.1,Q.symm z.2+c.2) :=
  rfl

variable [NormedSpace ℝ F]

theorem marked_actual_centered_product_smooth
    (Q : K ≃L[ℝ] L) (c : F × K) :
    ContDiff ℝ ∞ (markedActualCenteredProductHomeomorph Q c : (F × K) → (F × L)) ∧
      ContDiff ℝ ∞ ((markedActualCenteredProductHomeomorph Q c).symm : (F × L) → (F × K)) :=
  ⟨(contDiff_fst.sub contDiff_const).prodMk (Q.contDiff.comp (contDiff_snd.sub contDiff_const)),
   (contDiff_fst.add contDiff_const).prodMk ((Q.symm.contDiff.comp contDiff_snd).add contDiff_const)⟩

/-- The derivative of the real affine coordinate change, including at
the actual chart center, has the identity first block. -/
theorem marked_actual_centered_product_hasFDerivAt
    (Q : K ≃L[ℝ] L) (c z : F × K) :
    HasFDerivAt (markedActualCenteredProductHomeomorph Q c)
      ((ContinuousLinearEquiv.refl ℝ F).prodCongr Q).toContinuousLinearMap z := by
  let M := ((ContinuousLinearEquiv.refl ℝ F).prodCongr Q).toContinuousLinearMap
  have h := (M.hasFDerivAt (x := z-c)).comp z ((hasFDerivAt_id z).sub_const c)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

end Affine

end Cannas.ActualCoisotropicAffine

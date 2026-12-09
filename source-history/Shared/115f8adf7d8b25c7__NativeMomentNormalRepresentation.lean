import CannasHarness.NativeMomentNormalSymplectic

noncomputable section
open scoped BigOperators Classical

namespace CannasHarness.NativeDelzant

/-- The actual coordinate action, as a real-linear map. -/
def coordinateRotationLinear {n : ℕ} (q : NativeTorus n) :
    (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := coordinateRotation q
  map_add' u v := by
    funext i
    simp [coordinateRotation, mul_add]
  map_smul' a v := by
    funext i
    simp [coordinateRotation]
    ring

theorem coordinateRotation_hasFDerivAt {n : ℕ} (q : NativeTorus n) (z : Fin n → ℂ) :
    HasFDerivAt (coordinateRotation q) (coordinateRotationLinear q).toContinuousLinearMap z :=
  (coordinateRotationLinear q).toContinuousLinearMap.hasFDerivAt

/-- At a fixed point the derivative of a stabilizer element preserves
the actual moment differential kernel, including at singular points. -/
def momentKernelRotation {n : ℕ} {z : Fin n → ℂ} (q : NativeTorus n)
    (hq : coordinateRotation q z = z) (v : StandardMomentKernel z) : StandardMomentKernel z :=
  ⟨coordinateRotation q v.val, by
    change fderiv ℝ standardMoment z (coordinateRotation q v.val) = 0
    funext i
    by_cases hz : z i = 0
    · rw [fderiv_standardMoment_at_coordinate]
      simp [hz]
    · have hi : q i = 0 := (coordinateRotation_eq_iff_visiblePhase q z).1 hq i hz
      have hv : fderiv ℝ standardMoment z v.val = 0 := v.property
      have ht := congrFun hv i
      rw [fderiv_standardMoment_at_coordinate] at ht ⊢
      simpa [coordinateRotation, hi] using ht⟩

def normalCoordinateRotation {n : ℕ} {z : Fin n → ℂ} (q : NativeTorus n) :
    (ZeroCoordinate z → ℂ) ≃ₗ[ℝ] (ZeroCoordinate z → ℂ) where
  toFun v i := (AddCircle.toCircle (q i.val) : ℂ) * v i
  invFun v i := (AddCircle.toCircle (-q i.val) : ℂ) * v i
  left_inv v := by
    funext i
    have h := congrArg (fun c : Circle => (c : ℂ))
      (AddCircle.toCircle_add (-q i.val) (q i.val))
    simp only [neg_add_cancel, AddCircle.toCircle_zero, Circle.coe_one, Circle.coe_mul] at h
    change (AddCircle.toCircle (-q i.val) : ℂ) * ((AddCircle.toCircle (q i.val) : ℂ) * v i) = v i
    rw [← mul_assoc, ← h, one_mul]
  right_inv v := by
    funext i
    have h := congrArg (fun c : Circle => (c : ℂ))
      (AddCircle.toCircle_add (q i.val) (-q i.val))
    simp only [add_neg_cancel, AddCircle.toCircle_zero, Circle.coe_one, Circle.coe_mul] at h
    change (AddCircle.toCircle (q i.val) : ℂ) * ((AddCircle.toCircle (-q i.val) : ℂ) * v i) = v i
    rw [← mul_assoc, ← h, one_mul]
  map_add' u v := by funext i; exact mul_add _ _ _
  map_smul' a v := by
    funext i
    change (AddCircle.toCircle (q i.val) : ℂ) * (a • v i) = a • ((AddCircle.toCircle (q i.val) : ℂ) * v i)
    simp
    ring

/-- Conjugate by the actual quotient readout. On representatives it is
the action induced by the ambient derivative, as verified below. -/
def momentQuotientRotation {n : ℕ} {z : Fin n → ℂ} (q : NativeTorus n) :
    MomentNormalQuotient z ≃ₗ[ℝ] MomentNormalQuotient z :=
  (momentNormalQuotientEquiv z).trans
    ((normalCoordinateRotation q).trans (momentNormalQuotientEquiv z).symm)

theorem momentQuotientRotation_mk {n : ℕ} {z : Fin n → ℂ} (q : NativeTorus n)
    (hq : coordinateRotation q z = z) (v : StandardMomentKernel z) :
    momentQuotientRotation q (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (momentKernelRotation q hq v) := by
  apply (momentNormalQuotientEquiv z).injective
  simp only [momentQuotientRotation, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    momentNormalQuotientEquiv, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem momentQuotientRotation_omega {n : ℕ} {z : Fin n → ℂ} (q : NativeTorus n)
    (v w : MomentNormalQuotient z) :
    momentQuotientOmega (momentQuotientRotation q v) (momentQuotientRotation q w) =
      momentQuotientOmega v w := by
  simp only [momentQuotientOmega, momentQuotientRotation, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, normalCoordinateOmega]
  apply Finset.sum_congr rfl
  intro i _
  exact coordinateOmega_rotate (AddCircle.toCircle (q i.val)) _ _

theorem momentQuotientRotation_add {n : ℕ} {z : Fin n → ℂ} (q p : NativeTorus n)
    (v : MomentNormalQuotient z) :
    momentQuotientRotation (q + p) v = momentQuotientRotation q (momentQuotientRotation p v) := by
  apply (momentNormalQuotientEquiv z).injective
  simp only [momentQuotientRotation, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  funext i
  change (AddCircle.toCircle (q i.val + p i.val) : ℂ) * _ =
    (AddCircle.toCircle (q i.val) : ℂ) * ((AddCircle.toCircle (p i.val) : ℂ) * _)
  rw [AddCircle.toCircle_add, Circle.coe_mul, mul_assoc]

/-- The actual torus stabilizer acts faithfully on the normal quotient:
there is one independent standard circle character for each zero factor. -/
theorem momentQuotientRotation_stabilizer_faithful {n : ℕ} {z : Fin n → ℂ}
    (q : NativeTorus n) (hfix : coordinateRotation q z = z)
    (hid : ∀ v : MomentNormalQuotient z, momentQuotientRotation q v = v) : q = 0 := by
  funext i
  change q i = 0
  by_cases hz : z i = 0
  · let e := momentNormalQuotientEquiv z
    have h := congrArg (fun w => e w ⟨i,hz⟩) (hid (e.symm (fun _ => 1)))
    change (e (momentQuotientRotation q (e.symm (fun _ => 1)))) ⟨i,hz⟩ =
      (e (e.symm (fun _ => 1))) ⟨i,hz⟩ at h
    simp only [e, momentQuotientRotation, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h
    have hv : (AddCircle.toCircle (q i) : ℂ) = 1 := by
      change (AddCircle.toCircle (q i) : ℂ) * 1 = 1 at h
      simpa using h
    apply unitAddCirclePhase.injective
    apply Subtype.ext
    simpa [unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using hv
  · exact (coordinateRotation_eq_iff_visiblePhase q z).1 hfix i hz

end CannasHarness.NativeDelzant

import CannasHarness.CodexAIGCChapter29NativeHirzebruchRegular
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOrbitVelocity

/-! The genuine signed joint moment map for all real generators of
the weighted coordinate two-torus. The shifted zero-level is exactly
the original Hirzebruch level. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzRealDot (z w : ℂ) : ℝ := z.re*w.re+z.im*w.im

/-- The explicitly scaled moment map for the convention
dμ_ξ = ι_(ξ_M)ω with the standard dx ∧ dy symplectic pairing. -/
def hirzJointMoment (n : ℕ) (z : HirzAmbient) : ℝ × ℝ :=
  (-1/2:ℝ) • hirzConstraint n z

def hirzPairingDual (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

def hirzMomentComponent (n : ℕ) (a b : ℝ) (z : HirzAmbient) : ℝ :=
  hirzPairingDual a b (hirzJointMoment n z)

theorem hirzJointMoment_eq_zero_iff (n : ℕ) (z : HirzAmbient) :
    hirzJointMoment n z = 0 ↔ hirzConstraint n z = 0 := by
  unfold hirzJointMoment
  exact smul_eq_zero_iff_right (by norm_num)

theorem hirzJointMoment_invariant (n : ℕ) (g : HirzTorus) (z : HirzAmbient) :
    hirzJointMoment n (hirzScale n g z) = hirzJointMoment n z := by
  unfold hirzJointMoment
  rw [hirzConstraint_scale]

theorem hirzJointMoment_hasFDerivAt (n : ℕ) (z : HirzAmbient) :
    HasFDerivAt (hirzJointMoment n) ((-1/2:ℝ) • hirzConstraintLinear n z) z := by
  exact (hirzConstraint_hasFDerivAt n z).const_smul (-1/2:ℝ)

theorem hirzJointMoment_regular (n : ℕ) (z : HirzLevel n) :
    Function.Surjective (fderiv ℝ (hirzJointMoment n) z.val) := by
  let A := hirzConstraintLinear n z.val
  have hA : Function.Surjective A := by
    have h := hirzConstraint_regular n z
    rw [(hirzConstraint_hasFDerivAt n z.val).fderiv] at h
    exact h
  rw [(hirzJointMoment_hasFDerivAt n z.val).fderiv]
  intro y
  obtain ⟨x,hx⟩ := hA ((-2:ℝ) • y)
  refine ⟨x,?_⟩
  change (-1/2:ℝ) • A x = y
  rw [hx,smul_smul,show (-1/2:ℝ)*(-2)=1 by norm_num,one_smul]

theorem hirzConstraintLinear_eval (n : ℕ) (z w : HirzAmbient) :
    hirzConstraintLinear n z w =
      (2*(hirzRealDot (z.1 0) (w.1 0)+hirzRealDot (z.1 1) (w.1 1)),
        2*(hirzRealDot (z.2 0) (w.2 0)+hirzRealDot (z.2 1) (w.2 1)+
          (n:ℝ)*hirzRealDot (z.1 0) (w.1 0))) := by
  let h₁ := fun i ↦ sqNormDifferential (firstCoord i) z
  let h₂ := fun i ↦ sqNormDifferential (secondCoord i) z
  have hf (i : Fin 2) : h₁ i w = 2*hirzRealDot (z.1 i) (w.1 i) :=
    sqNormDifferential_apply (firstCoord i) z w
  have hs (i : Fin 2) : h₂ i w = 2*hirzRealDot (z.2 i) (w.2 i) :=
    sqNormDifferential_apply (secondCoord i) z w
  apply Prod.ext
  · change h₁ 0 w + h₁ 1 w = _
    rw [hf,hf]
    ring
  · change h₂ 0 w + h₂ 1 w + (n:ℝ)*h₁ 0 w = _
    rw [hs,hs,hf]
    ring

private theorem hirzComplexPairing_angle (a : ℝ) (z w : ℂ) :
    hirzComplexPairing ((a:ℂ)*Complex.I*z) w = -a*hirzRealDot z w := by
  simp only [hirzComplexPairing,hirzRealDot,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem hirzPairing_infinitesimal (n : ℕ) (a b : ℝ) (z w : HirzAmbient) :
    hirzStandardPairing (hirzInfinitesimal n a b z) w =
      -(a+(n:ℝ)*b)*hirzRealDot (z.1 0) (w.1 0)-a*hirzRealDot (z.1 1) (w.1 1)-
      b*hirzRealDot (z.2 0) (w.2 0)-b*hirzRealDot (z.2 1) (w.2 1) := by
  have h : ((a+(n:ℝ)*b:ℝ):ℂ) = (a:ℂ)+(n:ℂ)*(b:ℂ) := by push_cast; rfl
  change (hirzComplexPairing ((((a:ℂ)+(n:ℂ)*(b:ℂ))*Complex.I)*z.1 0) (w.1 0)+
      hirzComplexPairing ((a:ℂ)*Complex.I*z.1 1) (w.1 1))+
      (hirzComplexPairing ((b:ℂ)*Complex.I*z.2 0) (w.2 0)+
      hirzComplexPairing ((b:ℂ)*Complex.I*z.2 1) (w.2 1)) = _
  rw [← h,hirzComplexPairing_angle,hirzComplexPairing_angle,
    hirzComplexPairing_angle,hirzComplexPairing_angle]
  ring

/-- Joint Hamiltonian identity for every generator (a,b), on the
actual standard ambient form and actual exponential orbit curve. -/
theorem hirzMomentComponent_hamiltonian (n : ℕ) (a b : ℝ) (z w : HirzAmbient) :
    fderiv ℝ (hirzMomentComponent n a b) z w =
      hirzStandardPairing (deriv
        (fun t : ℝ ↦ hirzScale n (hirzTorusCurve a b t) z) 0) w := by
  have h := (hirzPairingDual a b).hasFDerivAt.comp z (hirzJointMoment_hasFDerivAt n z)
  have he : HasFDerivAt (hirzMomentComponent n a b)
      ((hirzPairingDual a b).comp ((-1/2:ℝ) • hirzConstraintLinear n z)) z := h
  rw [he.fderiv,hirzOrbit_deriv_zero,hirzPairing_infinitesimal]
  let d := hirzConstraintLinear n z
  change hirzPairingDual a b ((-1/2:ℝ) • d w) = _
  have hd := hirzConstraintLinear_eval n z w
  change d w = _ at hd
  rw [hd]
  change a*((-1/2:ℝ)*(2*(hirzRealDot (z.1 0) (w.1 0)+hirzRealDot (z.1 1) (w.1 1))))+
      b*((-1/2:ℝ)*(2*(hirzRealDot (z.2 0) (w.2 0)+hirzRealDot (z.2 1) (w.2 1)+
        (n:ℝ)*hirzRealDot (z.1 0) (w.1 0)))) = _
  ring

end CannasHarness.Delzant.Ch29Hirzebruch

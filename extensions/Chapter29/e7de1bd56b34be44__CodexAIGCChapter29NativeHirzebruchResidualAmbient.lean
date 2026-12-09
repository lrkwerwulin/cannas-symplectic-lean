import CannasHarness.CodexAIGCChapter29NativeHirzebruchResidualSmooth

/-! Actual orbit velocity, signed Hamiltonian derivatives, and
symplectic pullback for the residual coordinate torus upstairs. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

local notation "Iₐ" => 𝓘(ℝ,HirzAmbient)

def hirzResidualCLM (g : HirzTorus) : HirzAmbient →L[ℝ] HirzAmbient :=
  (ContinuousLinearMap.pi ![(g.2:ℂ) • firstCoord 0,firstCoord 1]).prod
    (ContinuousLinearMap.pi ![(g.1:ℂ) • secondCoord 0,secondCoord 1])

theorem hirzResidualCLM_apply (g : HirzTorus) (z : HirzAmbient) :
    hirzResidualCLM g z = hirzResidualScale g z := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem hirzResidualFixed_contMDiff (g : HirzTorus) :
    ContMDiff Iₐ Iₐ ∞ (hirzResidualScale g) := by
  have h : (⇑(hirzResidualCLM g)) = hirzResidualScale g := funext (hirzResidualCLM_apply g)
  rw [← h]
  exact (hirzResidualCLM g).contDiff.contMDiff

private theorem hirzResidualPair_unit (g : Circle) (u v : ℂ) :
    hirzComplexPairing ((g:ℂ)*u) ((g:ℂ)*v) = hirzComplexPairing u v := by
  have h := g.normSq_coe
  rw [Complex.normSq_apply] at h
  simp only [hirzComplexPairing,Complex.mul_re,Complex.mul_im]
  linear_combination (u.re*v.im-u.im*v.re)*h

theorem hirzResidualAmbient_pairing (g : HirzTorus) (u v : HirzAmbient) :
    hirzStandardPairing (hirzResidualScale g u) (hirzResidualScale g v) = hirzStandardPairing u v := by
  change (hirzComplexPairing ((g.2:ℂ)*u.1 0) ((g.2:ℂ)*v.1 0)+
      hirzComplexPairing (u.1 1) (v.1 1))+
      (hirzComplexPairing ((g.1:ℂ)*u.2 0) ((g.1:ℂ)*v.2 0)+hirzComplexPairing (u.2 1) (v.2 1)) = _
  simp only [hirzResidualPair_unit]
  rfl

theorem hirzResidualAmbient_pullback (g : HirzTorus) :
    Form.pullback (E := HirzAmbient) (hirzResidualScale g) hirzAmbientSymplectic.form =
      hirzAmbientSymplectic.form := by
  funext z
  have h : (⇑(hirzResidualCLM g)) = hirzResidualScale g := funext (hirzResidualCLM_apply g)
  have hD : mfderiv Iₐ Iₐ (hirzResidualScale g) z = hirzResidualCLM g := by
    rw [mfderiv_eq_fderiv,← h]
    exact (hirzResidualCLM g).hasFDerivAt.fderiv
  unfold Form.pullback
  rw [hD]
  ext w
  have h₁ : ![hirzResidualScale g (w 0),hirzResidualScale g (w 1)] = hirzResidualCLM g ∘ w := by
    funext i
    fin_cases i <;> exact (hirzResidualCLM_apply g _).symm
  have h₂ : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  change hirzAmbientAlt (hirzResidualCLM g ∘ w) = hirzAmbientAlt w
  calc
    _ = hirzStandardPairing (hirzResidualScale g (w 0)) (hirzResidualScale g (w 1)) :=
      (congrArg (fun a : Fin 2 → HirzAmbient ↦ hirzAmbientAlt a) h₁.symm).trans (hirzAmbientAlt_eval _ _)
    _ = hirzStandardPairing (w 0) (w 1) := hirzResidualAmbient_pairing g _ _
    _ = _ := (hirzAmbientAlt_eval _ _).symm.trans
      (congrArg (fun a : Fin 2 → HirzAmbient ↦ hirzAmbientAlt a) h₂)

def hirzResidualInfinitesimal (a b : ℝ) (z : HirzAmbient) : HirzAmbient :=
  (![(b:ℂ)*Complex.I*z.1 0,0],![(a:ℂ)*Complex.I*z.2 0,0])

private theorem hirzResidualAngle_hasDerivAt (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Circle.exp (a*t):ℂ)) ((a:ℂ)*Complex.I) 0 := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul (a:ℂ)).mul_const Complex.I).cexp
  simpa only [Circle.coe_exp,Complex.ofReal_mul,Complex.ofRealCLM_apply,
    Complex.ofReal_one,Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,
    one_mul,mul_one] using h

theorem hirzResidualOrbit_hasDerivAt (a b : ℝ) (z : HirzAmbient) :
    HasDerivAt (fun t ↦ hirzResidualScale (hirzTorusCurve a b t) z)
      (hirzResidualInfinitesimal a b z) 0 := by
  have hA : HasDerivAt (fun t ↦ (hirzResidualScale (hirzTorusCurve a b t) z).1)
      (hirzResidualInfinitesimal a b z).1 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hirzResidualAngle_hasDerivAt b).mul_const _
    · exact hasDerivAt_const _ _
  have hB : HasDerivAt (fun t ↦ (hirzResidualScale (hirzTorusCurve a b t) z).2)
      (hirzResidualInfinitesimal a b z).2 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (hirzResidualAngle_hasDerivAt a).mul_const _
    · exact hasDerivAt_const _ _
  exact hA.prodMk hB

def hirzResidualAmbientComponent (a b : ℝ) (z : HirzAmbient) : ℝ :=
  (-1/2:ℝ) * hirzPairingDual a b (hirzResidualAmbientCoords z)

private theorem hirzResidualSq_hasFDerivAt (C : HirzAmbient →L[ℝ] ℂ) (z : HirzAmbient) :
    HasFDerivAt (fun p ↦ Complex.normSq (C p)) (sqNormDifferential C z) z := by
  let r := Complex.reCLM.comp C
  let i := Complex.imCLM.comp C
  have hr := r.hasFDerivAt (x := z)
  have hi := i.hasFDerivAt (x := z)
  exact (hr.mul hr).add (hi.mul hi)

private theorem hirzResidualStd_angle (a b : ℝ) (z w : HirzAmbient) :
    hirzStandardPairing (hirzResidualInfinitesimal a b z) w =
      -a*hirzRealDot (z.2 0) (w.2 0)-b*hirzRealDot (z.1 0) (w.1 0) := by
  change (hirzComplexPairing ((b:ℂ)*Complex.I*z.1 0) (w.1 0) +
    hirzComplexPairing 0 (w.1 1)) +
    (hirzComplexPairing ((a:ℂ)*Complex.I*z.2 0) (w.2 0)+
     hirzComplexPairing 0 (w.2 1)) = _
  simp only [hirzComplexPairing,hirzRealDot,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.zero_re,Complex.zero_im]
  ring

/-- The actual ambient Hamiltonian convention is minus one half
of the positive printed squared-norm coordinates. -/
theorem hirzResidualAmbient_hamiltonian (a b : ℝ) (z w : HirzAmbient) :
    fderiv ℝ (hirzResidualAmbientComponent a b) z w =
      hirzStandardPairing (hirzResidualInfinitesimal a b z) w := by
  have h₁ := hirzResidualSq_hasFDerivAt (secondCoord 0) z
  have h₂ := hirzResidualSq_hasFDerivAt (firstCoord 0) z
  let D := (sqNormDifferential (secondCoord 0) z).prod
    (sqNormDifferential (firstCoord 0) z)
  have h₃ : HasFDerivAt hirzResidualAmbientCoords D z := h₁.prodMk h₂
  have h₄ := (((hirzPairingDual a b).hasFDerivAt).comp z h₃).const_mul (-1/2:ℝ)
  have h₅ : HasFDerivAt (hirzResidualAmbientComponent a b)
      ((-1/2:ℝ) • (hirzPairingDual a b).comp D) z := h₄
  rw [h₅.fderiv,hirzResidualStd_angle]
  change (-1/2:ℝ) * (a*(sqNormDifferential (secondCoord 0) z w)+
    b*(sqNormDifferential (firstCoord 0) z w)) = _
  rw [sqNormDifferential_apply,sqNormDifferential_apply]
  change (-1/2:ℝ) * (a*(2*hirzRealDot (z.2 0) (w.2 0))+
    b*(2*hirzRealDot (z.1 0) (w.1 0))) = _
  ring

end CannasHarness.Delzant.Ch29Hirzebruch

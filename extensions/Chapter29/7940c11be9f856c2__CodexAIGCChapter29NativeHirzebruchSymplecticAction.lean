import CannasHarness.CodexAIGCChapter29NativeHirzebruchAmbientForm
import CannasHarness.CodexAIGCChapter29NativeHirzebruchHamiltonian
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Genuine ambient symplectic invariance and smoothness of the
moment map on the same model as the native Cannas reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

def hirzScaleCLM (n : ℕ) (g : HirzTorus) : HirzAmbient →L[ℝ] HirzAmbient :=
  (ContinuousLinearMap.pi ![((g.1*g.2^n : Circle):ℂ) • firstCoord 0,
      (g.1:ℂ) • firstCoord 1]).prod
    (ContinuousLinearMap.pi ![(g.2:ℂ) • secondCoord 0,(g.2:ℂ) • secondCoord 1])

theorem hirzScaleCLM_apply (n : ℕ) (g : HirzTorus) (z : HirzAmbient) :
    hirzScaleCLM n g z = hirzScale n g z := by
  apply Prod.ext
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl

theorem hirzScale_hasFDerivAt (n : ℕ) (g : HirzTorus) (z : HirzAmbient) :
    HasFDerivAt (hirzScale n g) (hirzScaleCLM n g) z := by
  have h : (⇑(hirzScaleCLM n g)) = hirzScale n g := funext (hirzScaleCLM_apply n g)
  rw [← h]
  exact (hirzScaleCLM n g).hasFDerivAt

private theorem hirzComplexPairing_rotate (g : Circle) (z w : ℂ) :
    hirzComplexPairing ((g:ℂ)*z) ((g:ℂ)*w) = hirzComplexPairing z w := by
  have hg := g.normSq_coe
  unfold hirzComplexPairing
  simp only [Complex.normSq_apply] at hg
  simp only [Complex.mul_re,Complex.mul_im]
  linear_combination (z.re*w.im-z.im*w.re)*hg

/-- The literal derivative of the weighted torus action preserves
the actual four-coordinate standard symplectic pairing. -/
theorem hirzScale_preserves_pairing (n : ℕ) (g : HirzTorus) (u v : HirzAmbient) :
    hirzStandardPairing (hirzScale n g u) (hirzScale n g v) = hirzStandardPairing u v := by
  change (hirzComplexPairing ((((g.1*g.2^n : Circle):ℂ))*u.1 0)
        ((((g.1*g.2^n : Circle):ℂ))*v.1 0)+
      hirzComplexPairing ((g.1:ℂ)*u.1 1) ((g.1:ℂ)*v.1 1))+
      (hirzComplexPairing ((g.2:ℂ)*u.2 0) ((g.2:ℂ)*v.2 0)+
        hirzComplexPairing ((g.2:ℂ)*u.2 1) ((g.2:ℂ)*v.2 1)) = _
  simp only [hirzComplexPairing_rotate]
  rfl

/-- Actual intrinsic pullback equality on the ambient vector
manifold, using the native Form.pullback interface. -/
theorem hirzScale_pullback (n : ℕ) (g : HirzTorus) :
    Form.pullback (E := HirzAmbient) (hirzScale n g) hirzAmbientForm = hirzAmbientForm := by
  funext p
  have hD : mfderiv 𝓘(ℝ,HirzAmbient) 𝓘(ℝ,HirzAmbient) (hirzScale n g) p = hirzScaleCLM n g := by
    rw [mfderiv_eq_fderiv]
    exact (hirzScale_hasFDerivAt n g p).fderiv
  unfold Form.pullback hirzAmbientForm
  rw [hD]
  ext w
  have h : (hirzScaleCLM n g) ∘ w = ![hirzScale n g (w 0),hirzScale n g (w 1)] := by
    funext i
    fin_cases i <;> exact hirzScaleCLM_apply n g _
  have hw : ![w 0,w 1] = w := by
    funext i
    fin_cases i <;> rfl
  change hirzAmbientAlt ((hirzScaleCLM n g) ∘ w) = hirzAmbientAlt w
  calc
    _ = hirzStandardPairing (hirzScale n g (w 0)) (hirzScale n g (w 1)) :=
      (congrArg (fun v : Fin 2 → HirzAmbient ↦ hirzAmbientAlt v) h).trans
        (hirzAmbientAlt_eval _ _)
    _ = hirzStandardPairing (w 0) (w 1) := hirzScale_preserves_pairing n g _ _
    _ = _ := (hirzAmbientAlt_eval _ _).symm.trans
      (congrArg (fun v : Fin 2 → HirzAmbient ↦ hirzAmbientAlt v) hw)

private theorem hirzNormSq_comp_contDiff (C : HirzAmbient →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun z ↦ Complex.normSq (C z)) := by
  let r := Complex.reCLM.comp C
  let i := Complex.imCLM.comp C
  have h : ContDiff ℝ ∞ (fun z ↦ r z*r z+i z*i z) :=
    (r.contDiff.mul r.contDiff).add (i.contDiff.mul i.contDiff)
  exact h

theorem hirzJointMoment_contDiff (n : ℕ) : ContDiff ℝ ∞ (hirzJointMoment n) := by
  have h₀ := hirzNormSq_comp_contDiff (firstCoord 0)
  have h₁ := hirzNormSq_comp_contDiff (firstCoord 1)
  have h₂ := hirzNormSq_comp_contDiff (secondCoord 0)
  have h₃ := hirzNormSq_comp_contDiff (secondCoord 1)
  have hc₁ : ContDiff ℝ ∞ (fun _ : HirzAmbient ↦ (1:ℝ)) := contDiff_const
  have hcn : ContDiff ℝ ∞ (fun _ : HirzAmbient ↦ (n:ℝ)) := contDiff_const
  have hcn₁ : ContDiff ℝ ∞ (fun _ : HirzAmbient ↦ (n:ℝ)+1) := contDiff_const
  have h₄ := (h₀.add h₁).sub hc₁
  have h₅ := ((h₂.add h₃).add (hcn.mul h₀)).sub hcn₁
  exact (h₄.prodMk h₅).const_smul (-1/2:ℝ)

end CannasHarness.Delzant.Ch29Hirzebruch

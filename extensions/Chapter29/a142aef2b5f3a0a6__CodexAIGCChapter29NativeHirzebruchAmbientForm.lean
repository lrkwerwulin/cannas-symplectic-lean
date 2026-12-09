import CannasHarness.CodexAIGCChapter29NativeHirzebruchRegular
import CannasHarness.CodexAIGCChapter29NativeHirzebruchOrbitVelocity
import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The canonical constant two-form on the original complex
four-space is an actual smooth closed nondegenerate form, in the
same native representation used by the regular reduction charts. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

open scoped Manifold ContDiff
open CannasHarness.Smooth

namespace CannasHarness.Delzant.Ch29Hirzebruch

private def hirzTwoLinearProd (l m : HirzAmbient →L[ℝ] ℝ) : HirzAmbient [×2]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 2 ℝ).compContinuousLinearMap ![l,m]

private theorem hirzTwoLinearProd_eval (l m : HirzAmbient →L[ℝ] ℝ) (v : Fin 2 → HirzAmbient) :
    hirzTwoLinearProd l m v = l (v 0) * m (v 1) := by
  simp [hirzTwoLinearProd,List.ofFn_succ]

private def hirzWedge (l m : HirzAmbient →L[ℝ] ℝ) :
    HirzAmbient [⋀^Fin 2]→L[ℝ] ℝ where
  toContinuousMultilinearMap := hirzTwoLinearProd l m - hirzTwoLinearProd m l
  map_eq_zero_of_eq' := by
    intro v i j hp hn
    change hirzTwoLinearProd l m v - hirzTwoLinearProd m l v = 0
    rw [hirzTwoLinearProd_eval,hirzTwoLinearProd_eval]
    fin_cases i <;> fin_cases j
    · exact (hn rfl).elim
    · change v 0 = v 1 at hp
      simp [hp,mul_comm]
    · change v 1 = v 0 at hp
      simp [hp,mul_comm]
    · exact (hn rfl).elim

private theorem hirzWedge_eval (l m : HirzAmbient →L[ℝ] ℝ) (u v : HirzAmbient) :
    hirzWedge l m ![u,v] = l u * m v - m u * l v := by
  change hirzTwoLinearProd l m ![u,v] - hirzTwoLinearProd m l ![u,v] = _
  rw [hirzTwoLinearProd_eval,hirzTwoLinearProd_eval]
  rfl

private def hirzCoordWedge (C : HirzAmbient →L[ℝ] ℂ) : HirzAmbient [⋀^Fin 2]→L[ℝ] ℝ :=
  hirzWedge (Complex.reCLM.comp C) (Complex.imCLM.comp C)

private theorem hirzCoordWedge_eval (C : HirzAmbient →L[ℝ] ℂ) (u v : HirzAmbient) :
    hirzCoordWedge C ![u,v] = hirzComplexPairing (C u) (C v) := by
  rw [hirzCoordWedge,hirzWedge_eval]
  rfl

def hirzAmbientAlt : HirzAmbient [⋀^Fin 2]→L[ℝ] ℝ :=
  (hirzCoordWedge (firstCoord 0) + hirzCoordWedge (firstCoord 1)) +
    (hirzCoordWedge (secondCoord 0) + hirzCoordWedge (secondCoord 1))

theorem hirzAmbientAlt_eval (u v : HirzAmbient) :
    hirzAmbientAlt ![u,v] = hirzStandardPairing u v := by
  simp only [hirzAmbientAlt,ContinuousAlternatingMap.add_apply,hirzCoordWedge_eval]
  rfl

private def hirzRotI (z : HirzAmbient) : HirzAmbient :=
  (fun i ↦ Complex.I*z.1 i,fun i ↦ Complex.I*z.2 i)

private theorem hirzComplexPairing_I (z : ℂ) :
    hirzComplexPairing z (Complex.I*z) = Complex.normSq z := by
  simp only [hirzComplexPairing,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im]
  ring

theorem hirzStandardPairing_nondegenerate {u : HirzAmbient}
    (h : ∀ v, hirzStandardPairing u v = 0) : u = 0 := by
  have h0 := h (hirzRotI u)
  change (hirzComplexPairing (u.1 0) (Complex.I*u.1 0) +
    hirzComplexPairing (u.1 1) (Complex.I*u.1 1)) +
    (hirzComplexPairing (u.2 0) (Complex.I*u.2 0) +
    hirzComplexPairing (u.2 1) (Complex.I*u.2 1)) = 0 at h0
  simp only [hirzComplexPairing_I] at h0
  have h₀ := Complex.normSq_nonneg (u.1 0)
  have h₁ := Complex.normSq_nonneg (u.1 1)
  have h₂ := Complex.normSq_nonneg (u.2 0)
  have h₃ := Complex.normSq_nonneg (u.2 1)
  have k₀ : u.1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith only [h0,h₀,h₁,h₂,h₃])
  have k₁ : u.1 1 = 0 := Complex.normSq_eq_zero.mp (by linarith only [h0,h₀,h₁,h₂,h₃])
  have k₂ : u.2 0 = 0 := Complex.normSq_eq_zero.mp (by linarith only [h0,h₀,h₁,h₂,h₃])
  have k₃ : u.2 1 = 0 := Complex.normSq_eq_zero.mp (by linarith only [h0,h₀,h₁,h₂,h₃])
  apply Prod.ext
  · funext i
    fin_cases i
    · exact k₀
    · exact k₁
  · funext i
    fin_cases i
    · exact k₂
    · exact k₃

def hirzAmbientForm : Form HirzAmbient HirzAmbient 2 := fun _ ↦ hirzAmbientAlt

theorem hirzAmbientForm_eval (p u v : HirzAmbient) :
    hirzAmbientForm.eval₂ p u v = hirzStandardPairing u v :=
  hirzAmbientAlt_eval u v

private theorem hirzAmbientForm_inChart (p : HirzAmbient) :
    hirzAmbientForm.inChart p = Function.const HirzAmbient hirzAmbientAlt := by
  funext q
  unfold Form.inChart Form.pullback hirzAmbientForm
  rw [chartAt_self_eq,OpenPartialHomeomorph.refl_symm]
  change hirzAmbientAlt.compContinuousLinearMap
    (mfderiv 𝓘(ℝ,HirzAmbient) 𝓘(ℝ,HirzAmbient) id q) = hirzAmbientAlt
  rw [mfderiv_id]
  ext w
  rfl

/-- The actual ambient form as a native Cannas symplectic form, not
only a pointwise pairing. -/
def hirzAmbientSymplectic : SymplecticForm HirzAmbient HirzAmbient where
  form := hirzAmbientForm
  isSymplectic := by
    refine ⟨?_,?_,?_⟩
    · intro p
      rw [hirzAmbientForm_inChart]
      exact contDiffOn_const
    · intro p x _
      rw [hirzAmbientForm_inChart]
      unfold extDerivWithin
      rw [fderivWithin_const]
      change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ HirzAmbient ℝ
        (0 : HirzAmbient →L[ℝ] HirzAmbient [⋀^Fin 2]→L[ℝ] ℝ) = 0
      exact map_zero _
    · intro p u hu
      apply hirzStandardPairing_nondegenerate
      intro v
      rw [← hirzAmbientForm_eval p]
      exact hu v

end CannasHarness.Delzant.Ch29Hirzebruch

import CannasHarness.Chapter17ActualKodairaThurstonSymplecticAction
import CannasHarness.Chapter17ActualKodairaThurstonComplexDeck
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-! The literal printed two-form written through the true inverse of the
already accepted Kodaira–Thurston real/complex coordinates. The only
nonlinear part of that inverse contributes a repeated real covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

noncomputable section
open Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

private def ktZetaReCLM : KTComplex →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private def ktZetaImCLM : KTComplex →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private def ktEtaReCLM : KTComplex →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private def ktEtaImCLM : KTComplex →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

/-- The actual derivative of the old inverse coordinate map. -/
def ktInverseCoordLinear (w : KTComplex) : KTComplex →L[ℝ] Phase :=
  ContinuousLinearMap.pi
    ![ktEtaImCLM + w.1.re • ktZetaReCLM, ktEtaReCLM, ktZetaReCLM, ktZetaImCLM]

theorem ktInverseCoordLinear_apply (w u : KTComplex) :
    ktInverseCoordLinear w u = ![u.2.im + w.1.re*u.1.re,u.2.re,u.1.re,u.1.im] := by
  funext i
  fin_cases i <;> rfl

theorem ktRealCoordinates_hasFDerivAt (w : KTComplex) :
    HasFDerivAt ktRealCoordinates (ktInverseCoordLinear w) w := by
  unfold ktInverseCoordLinear
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun t : KTComplex => t.2.im + t.1.re ^ 2 / 2)
      (ktEtaImCLM + w.1.re • ktZetaReCLM) w
    have hd := ktEtaImCLM.hasFDerivAt.add
      ((ktZetaReCLM.hasFDerivAt (x := w)).pow 2 |>.const_mul (1/2 : ℝ))
    have he :
        ((ktEtaImCLM : KTComplex → ℝ) + (fun t => (1/2 : ℝ) * (ktZetaReCLM t)^2)) =
          (fun t : KTComplex => t.2.im + t.1.re ^ 2 / 2) := by
      funext t
      change t.2.im + (1/2 : ℝ) * t.1.re^2 = t.2.im + t.1.re^2/2
      ring
    rw [he] at hd
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro t
    simp [ktZetaReCLM,ktEtaImCLM,smul_eq_mul]
    ring
  · change HasFDerivAt ktEtaReCLM ktEtaReCLM w
    exact ktEtaReCLM.hasFDerivAt
  · change HasFDerivAt ktZetaReCLM ktZetaReCLM w
    exact ktZetaReCLM.hasFDerivAt
  · change HasFDerivAt ktZetaImCLM ktZetaImCLM w
    exact ktZetaImCLM.hasFDerivAt

def ktCanonicalTwoFormInChart : KTComplex [⋀^Fin 2]→L[ℝ] ℝ :=
  printedTwoForm.compContinuousLinearMap (ktInverseCoordLinear 0)

def ktCanonicalChartPair (u v : KTComplex) : ℝ :=
  u.2.im*v.1.re-u.1.re*v.2.im + (u.2.re*v.1.im-u.1.im*v.2.re)

theorem ktCanonicalTwoFormInChart_eval (v : Fin 2 → KTComplex) :
    ktCanonicalTwoFormInChart v = ktCanonicalChartPair (v 0) (v 1) := by
  change printedPair (ktInverseCoordLinear 0 (v 0)) (ktInverseCoordLinear 0 (v 1)) = _
  rw [ktInverseCoordLinear_apply,ktInverseCoordLinear_apply]
  simp [printedPair,ktCanonicalChartPair]

/-- Genuine pullback by the actual inverse derivative is the same
constant two-form for every basepoint, not merely at the origin. -/
theorem ktCanonicalTwoForm_pullback_inverse_chart (w : KTComplex) :
    printedTwoForm.compContinuousLinearMap (fderiv ℝ ktRealCoordinates w) =
      ktCanonicalTwoFormInChart := by
  rw [(ktRealCoordinates_hasFDerivAt w).fderiv]
  apply ContinuousAlternatingMap.ext
  intro a
  rw [ktCanonicalTwoFormInChart_eval]
  change printedPair (ktInverseCoordLinear w (a 0)) (ktInverseCoordLinear w (a 1)) = _
  rw [ktInverseCoordLinear_apply,ktInverseCoordLinear_apply]
  simp [printedPair,ktCanonicalChartPair]
  ring

/-- The same constant chart two-form is invariant under the actual
complex-affine linear part of every original deck action. -/
theorem ktCanonicalTwoForm_complex_deck_linear (g : Coordinates) :
    ktCanonicalTwoFormInChart.compContinuousLinearMap ((ktComplexDeckLinear g).restrictScalars ℝ) =
      ktCanonicalTwoFormInChart := by
  apply ContinuousAlternatingMap.ext
  intro a
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ktCanonicalTwoFormInChart_eval,
    ktCanonicalTwoFormInChart_eval]
  change ktCanonicalChartPair (ktComplexDeckLinear g (a 0)) (ktComplexDeckLinear g (a 1)) =
    ktCanonicalChartPair (a 0) (a 1)
  rw [ktComplexDeckLinear_apply,ktComplexDeckLinear_apply]
  simp [ktCanonicalChartPair,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  ring

/-- Nondegeneracy on the actual four-real-dimensional chart model. -/
theorem ktCanonicalTwoFormInChart_nondegenerate (u : KTComplex)
    (h : ∀ v : KTComplex, ktCanonicalTwoFormInChart ![u,v] = 0) : u = 0 := by
  let v : KTComplex := (⟨u.2.im,u.2.re⟩,⟨-u.1.im,-u.1.re⟩)
  have hh := h v
  rw [ktCanonicalTwoFormInChart_eval] at hh
  have hsum : u.1.re^2 + u.1.im^2 + u.2.re^2 + u.2.im^2 = 0 := by
    change u.2.im*u.2.im - u.1.re*(-u.1.re) +
      (u.2.re*u.2.re-u.1.im*(-u.1.im)) = 0 at hh
    linarith only [hh]
  have ha : u.1.re = 0 := by
    by_contra hne
    linarith only [hsum,sq_pos_of_ne_zero hne,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]
  have hb : u.1.im = 0 := by
    by_contra hne
    linarith only [hsum,sq_pos_of_ne_zero hne,sq_nonneg u.1.re,sq_nonneg u.2.re,sq_nonneg u.2.im]
  have hc : u.2.re = 0 := by
    by_contra hne
    linarith only [hsum,sq_pos_of_ne_zero hne,sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.im]
  have hd : u.2.im = 0 := by
    by_contra hne
    linarith only [hsum,sq_pos_of_ne_zero hne,sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re]
  apply Prod.ext
  · exact Complex.ext ha hb
  · exact Complex.ext hc hd

#print axioms ktRealCoordinates_hasFDerivAt
#print axioms ktCanonicalTwoFormInChart_eval
#print axioms ktCanonicalTwoForm_pullback_inverse_chart
#print axioms ktCanonicalTwoForm_complex_deck_linear
#print axioms ktCanonicalTwoFormInChart_nondegenerate

end CannasHarness.Ch17ActualKodairaThurston

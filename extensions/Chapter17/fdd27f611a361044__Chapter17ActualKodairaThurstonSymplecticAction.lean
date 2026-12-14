import CannasHarness.Chapter17ActualKodairaThurstonDeckGroup
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Actual derivative preservation of the two-form printed in the
Kodaira–Thurston example, for all elements of the actual subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

noncomputable section
open ContinuousLinearMap ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Ch17ActualKodairaThurston

private def phaseProjection (i : Fin 4) : Phase →L[ℝ] ℝ := ContinuousLinearMap.proj i

def affineLinearPart (g : Coordinates) : Phase →L[ℝ] Phase :=
  ContinuousLinearMap.pi ![phaseProjection 0,
    phaseProjection 1+(g.d : ℝ) • phaseProjection 3,phaseProjection 2,phaseProjection 3]

theorem affineLinearPart_eval (g : Coordinates) (u : Phase) :
    affineLinearPart g u = ![u 0,u 1+(g.d : ℝ)*u 3,u 2,u 3] := by
  funext i
  fin_cases i <;> simp [affineLinearPart,phaseProjection,smul_eq_mul]

private theorem affine_eq_linear_add (g : Coordinates) :
    affineDeck g = fun z => affineLinearPart g z + affineDeck g 0 := by
  funext z i
  have h := affineLinearPart_eval g z
  rw [Pi.add_apply,h]
  fin_cases i <;> simp [affineDeck]
  ring

theorem affineDeck_hasFDerivAt (g : Coordinates) (z : Phase) :
    HasFDerivAt (affineDeck g) (affineLinearPart g) z := by
  rw [affine_eq_linear_add]
  exact (affineLinearPart g).hasFDerivAt.add_const (affineDeck g 0)

theorem affineDeck_smooth (g : Coordinates) : ContDiff ℝ ∞ (affineDeck g) := by
  rw [affine_eq_linear_add]
  have hL : ContDiff ℝ ∞ (fun z : Phase => affineLinearPart g z) := (affineLinearPart g).contDiff
  exact hL.add contDiff_const

def printedPair (u v : Phase) : ℝ :=
  u 0*v 2-u 2*v 0 + (u 1*v 3-u 3*v 1)

/-- dx₁∧dy₁ + dx₂∧dy₂ on the literal real coordinate space. -/
def printedTwoForm : Phase [⋀^Fin 2]→L[ℝ] ℝ where
  toFun a := printedPair (a 0) (a 1)
  map_update_add' a i u v := by
    fin_cases i <;> simp [printedPair,Function.update_of_ne] <;> ring
  map_update_smul' a i c u := by
    fin_cases i <;> simp [printedPair,Function.update_of_ne] <;> ring
  map_eq_zero_of_eq' a i j hEq hNe := by
    fin_cases i <;> fin_cases j <;> simp_all [printedPair] <;> ring
  cont := by
    unfold printedPair
    fun_prop

theorem printedTwoForm_eval (u v : Phase) :
    printedTwoForm ![u,v] = printedPair u v := by rfl

theorem affineLinearPart_preserves_printedForm (g : Coordinates) (u v : Phase) :
    printedTwoForm ![affineLinearPart g u,affineLinearPart g v] = printedTwoForm ![u,v] := by
  rw [printedTwoForm_eval,printedTwoForm_eval,affineLinearPart_eval,affineLinearPart_eval]
  simp [printedPair]
  ring

private theorem printedGamma_as_affine (γ : PrintedGamma) :
    ∃ g : Coordinates, (fun z : Phase => γ.val z) = affineDeck g := by
  have hm : γ.val ∈ deckRepresentation.range :=
    (show PrintedGamma ≤ deckRepresentation.range from actual_printedGamma_eq_range.le) γ.property
  obtain ⟨g,hg⟩ := hm
  exact ⟨g,funext fun z => (congrArg (fun f : Equiv.Perm Phase => f z) hg).symm⟩

theorem original_gamma_transformation_smooth (γ : PrintedGamma) :
    ContDiff ℝ ∞ (fun z : Phase => γ.val z) := by
  obtain ⟨g,hg⟩ := printedGamma_as_affine γ
  rw [hg]
  exact affineDeck_smooth g

/-- The actual smooth inverse is present, since inverse stays in the
same concrete group, and its derivative pullback preserves the genuine
ambient form at every point; no quotient smooth atlas is asserted. -/
theorem original_all_gamma_preserve_printed_twoForm (γ : PrintedGamma)
    (z u v : Phase) :
    printedTwoForm ![fderiv ℝ (fun x : Phase => γ.val x) z u,
      fderiv ℝ (fun x : Phase => γ.val x) z v] = printedTwoForm ![u,v] := by
  obtain ⟨g,hg⟩ := printedGamma_as_affine γ
  rw [hg,(affineDeck_hasFDerivAt g z).fderiv]
  exact affineLinearPart_preserves_printedForm g u v

#print axioms affineDeck_hasFDerivAt
#print axioms original_gamma_transformation_smooth
#print axioms original_all_gamma_preserve_printed_twoForm

end CannasHarness.Ch17ActualKodairaThurston

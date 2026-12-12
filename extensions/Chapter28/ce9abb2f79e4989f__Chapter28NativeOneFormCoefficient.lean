import CannasHarness.Chapter28VectorLogOneForm

/-! Native closed alternating1-forms, not an assumed derivative symmetry,
are converted to actual covector coefficients for their radial integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28NativeOneFormCoefficient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def oneToDual : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem oneToDual_apply (A : E [⋀^Fin 1]→L[ℝ] ℝ) (a : E) :
    oneToDual A a = A ![a] := by
  have H := congrArg (fun B : E [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![a])
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).apply_symm_apply A)
  exact H

def oneCoefficient (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x : E) : E →L[ℝ] ℝ := oneToDual (η x)

@[simp] theorem oneCoefficient_apply (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) (x a : E) :
    oneCoefficient η x a = η x ![a] := oneToDual_apply _ _

theorem oneCoefficient_contDiffOn (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) {U : Set E}
    (hη : ContDiffOn ℝ ∞ η U) : ContDiffOn ℝ ∞ (oneCoefficient η) U := by
  change ContDiffOn ℝ ∞ ((oneToDual (E := E)) ∘ η) U
  exact ContDiff.comp_contDiffOn (𝕜 := ℝ) (E := E)
    (F := E [⋀^Fin 1]→L[ℝ] ℝ) (G := E →L[ℝ] ℝ)
    (g := oneToDual (E := E)) (f := η)
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin 1]→L[ℝ] ℝ)
      (F := E →L[ℝ] ℝ) (oneToDual (E := E))) hη

theorem oneCoefficient_fderiv (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) {x : E}
    (hη : DifferentiableAt ℝ η x) (a b : E) :
    fderiv ℝ (oneCoefficient η) x a b = (fderiv ℝ η x a) ![b] := by
  have ht : HasFDerivAt (oneToDual (E := E)) (oneToDual (E := E)) (η x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := E [⋀^Fin 1]→L[ℝ] ℝ)
      (F := E →L[ℝ] ℝ) (oneToDual (E := E))
  have H := HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E [⋀^Fin 1]→L[ℝ] ℝ)
    (G := E →L[ℝ] ℝ) x ht hη.hasFDerivAt
  exact (congrArg (fun T : E →L[ℝ] (E →L[ℝ] ℝ) ↦ T a b) H.fderiv).trans (oneToDual_apply _ b)

/-- ACTUAL native exterior closedness implies coefficient derivative symmetry. -/
theorem closed_oneCoefficient_symmetric (η : E → E [⋀^Fin 1]→L[ℝ] ℝ) {x : E}
    (hη : DifferentiableAt ℝ η x) (hc : extDeriv η x = 0) (a b : E) :
    fderiv ℝ (oneCoefficient η) x a b = fderiv ℝ (oneCoefficient η) x b a := by
  rw [oneCoefficient_fderiv η hη,oneCoefficient_fderiv η hη]
  have H := congrArg (fun B : E [⋀^Fin 2]→L[ℝ] ℝ ↦ B ![a,b]) hc
  change ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ η x) ![a,b] = 0 at H
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two] at H
  have h0 : (0 : Fin 2).removeNth (![a,b] : Fin 2 → E) = ![b] := by funext i; fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth (![a,b] : Fin 2 → E) = ![a] := by funext i; fin_cases i; rfl
  simp only [h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
    pow_zero,pow_one,one_smul,neg_smul] at H
  linarith

end CannasHarness.Chapter28NativeOneFormCoefficient

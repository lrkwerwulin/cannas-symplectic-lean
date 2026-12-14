import CannasHarness.HW20ActualRowRelativeMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! Native real chart calculus for d(dF·Fᴴ), with the actual derivative
of the true matrix coefficient, the stock alternatization, and the
cancellation of the genuine symmetric chart Hessian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section
open Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.Chapter25ActualRectangularConnectionCalculus

open CannasHarness.Smooth.HW20ActualRowRelativeMatrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ

/-- Stock real continuous-linear change of type from a single input
to the same input encoded as a one-slot alternating map. -/
private def oneSlotCLM (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    (U →L[ℝ] V) →L[ℝ] U [⋀^Fin 1]→L[ℝ] V :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := U) (F := V)
    (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

/-- A literal local exterior derivative for the actual degree-one
continuous-linear coefficient, with the native stock alternatization. -/
def actualRectangularExteriorOne (α : X → X →L[ℝ] S) (x : X) :
    X [⋀^Fin 2]→L[ℝ] S :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((oneSlotCLM X S).comp (fderiv ℝ α x))

theorem actualRectangularExteriorOne_eval (α : X → X →L[ℝ] S) (x u v : X) :
    actualRectangularExteriorOne α x ![u,v] =
      fderiv ℝ α x u v - fderiv ℝ α x v u := by
  rw [actualRectangularExteriorOne,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  have hu : Fin.removeNth (0 : Fin 2) (![u,v] : Fin 2 → X) (0 : Fin 1) = v := rfl
  have hv : Fin.removeNth (1 : Fin 2) (![u,v] : Fin 2 → X) (0 : Fin 1) = u := rfl
  change (-1 : ℤ)^((0 : Fin 2) : ℕ) • fderiv ℝ α x u
      (Fin.removeNth (0 : Fin 2) (![u,v] : Fin 2 → X) (0 : Fin 1)) +
    (-1 : ℤ)^((1 : Fin 2) : ℕ) • fderiv ℝ α x v
      (Fin.removeNth (1 : Fin 2) (![u,v] : Fin 2 → X) (0 : Fin 1)) = _
  rw [hu,hv]
  simp [sub_eq_add_neg]

/-- The original continuous-linear one-form in a native chart: its
first slot is the actual derivative of the physical frame F. -/
def actualRectangularConnectionCoefficient (F : X → R) (x : X) : X →L[ℝ] S :=
  ((actualRowRelativeMatrixBilinear ι κ).flip (F x)).comp (fderiv ℝ F x)

theorem actualRectangularConnectionCoefficient_apply (F : X → R) (x v : X) :
    actualRectangularConnectionCoefficient F x v = fderiv ℝ F x v * (F x)ᴴ := rfl

theorem actualRectangularConnectionCoefficient_smooth {F : X → R} {U : Set X}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (actualRectangularConnectionCoefficient F) U := by
  let B : R →L[ℝ] R →L[ℝ] S := (actualRowRelativeMatrixBilinear ι κ).flip
  have hB : ContDiff ℝ ∞ (fun v : R ↦ B v) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := R) (F := (R →L[ℝ] S)) (n := ∞) B
  exact (hB.fun_comp_contDiffOn hF).clm_comp (hF.fderiv_of_isOpen hU (by simp))

private theorem coefficient_jet {F : X → R} {x : X} (hf : ContDiffAt ℝ ∞ F x)
    (u v : X) :
    fderiv ℝ (actualRectangularConnectionCoefficient F) x u v =
      fderiv ℝ (fderiv ℝ F) x u v * (F x)ᴴ + fderiv ℝ F x v * (fderiv ℝ F x u)ᴴ := by
  let B : R →L[ℝ] R →L[ℝ] S := (actualRowRelativeMatrixBilinear ι κ).flip
  let D := fderiv ℝ F
  let H := fderiv ℝ D x
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hf' : HasFDerivAt F (D x) x := (hf.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt D H x :=
    ((hf.fderiv_right (m := 1) (by convert h₂ using 1; norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hBF : HasFDerivAt (fun y ↦ B (F y)) (B.comp (D x)) x := B.hasFDerivAt.comp x hf'
  change fderiv ℝ (fun y ↦ (B (F y)).comp (D y)) x u v = _
  exact congrArg (fun T : X →L[ℝ] X →L[ℝ] S ↦ T u v) (hBF.clm_comp hD).fderiv

/-- The actual local dθ: the symmetric chart Hessian cancels, leaving
exactly the two antisymmetric products of the actual first jets. -/
theorem actualRectangularConnectionExterior_eval {F : X → R} {x : X}
    (hf : ContDiffAt ℝ ∞ F x) (u v : X) :
    actualRectangularExteriorOne (actualRectangularConnectionCoefficient F) x ![u,v] =
      fderiv ℝ F x v * (fderiv ℝ F x u)ᴴ - fderiv ℝ F x u * (fderiv ℝ F x v)ᴴ := by
  let H := fderiv ℝ (fderiv ℝ F) x
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hSym : H u v = H v u := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact h₂) u v
  rw [actualRectangularExteriorOne_eval,coefficient_jet hf u v,coefficient_jet hf v u]
  change H u v * (F x)ᴴ + fderiv ℝ F x v * (fderiv ℝ F x u)ᴴ -
    (H v u * (F x)ᴴ + fderiv ℝ F x u * (fderiv ℝ F x v)ᴴ) = _
  rw [hSym,add_sub_add_left_eq_sub]

#print axioms actualRectangularExteriorOne_eval
#print axioms actualRectangularConnectionCoefficient_apply
#print axioms actualRectangularConnectionCoefficient_smooth
#print axioms actualRectangularConnectionExterior_eval
end CannasHarness.Smooth.Chapter25ActualRectangularConnectionCalculus

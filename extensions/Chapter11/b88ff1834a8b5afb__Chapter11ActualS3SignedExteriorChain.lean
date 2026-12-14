import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Ring

/-! Signed exterior derivative under a true C² coordinate change:
an explicit local proof for the two S³ primitive charts of Cannas p.65.
The Hessian terms are genuinely computed and then cancel by symmetry. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open scoped ContDiff
open Function

abbrev X := Fin 3 → ℝ
abbrev Cov := X →L[ℝ] ℝ
abbrev AltOne := X [⋀^Fin 1]→L[ℝ] ℝ
abbrev AltTwo := X [⋀^Fin 2]→L[ℝ] ℝ

def covToActualOne : Cov →L[ℝ] AltOne :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
    Cov ≃ₗᵢ[ℝ] AltOne).toContinuousLinearEquiv.toContinuousLinearMap

def actualCoordinateExterior (A : X → Cov) (x : X) : AltTwo :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (covToActualOne ∘ A) x)

def actualCoordinatePullOne (F : X → X) (A : X → Cov) (x : X) : Cov :=
  (A (F x)).comp (fderiv ℝ F x)

def actualCoordinatePullTwo (F : X → X) (B : X → AltTwo) (x : X) : AltTwo :=
  (B (F x)).compContinuousLinearMap (fderiv ℝ F x)

theorem actual_coordinate_exterior_on_slots {A : X → Cov} {x : X}
    (hA : DifferentiableAt ℝ A x) (u : Fin 2 → X) :
    actualCoordinateExterior A x u =
      fderiv ℝ A x (u 0) (u 1) - fderiv ℝ A x (u 1) (u 0) := by
  have hD := (covToActualOne.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [actualCoordinateExterior, hD, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  change (1 : ℤ) • fderiv ℝ A x (u 0) (u 1) +
    (-1 : ℤ) • fderiv ℝ A x (u 1) (u 0) = _
  simp only [one_zsmul, neg_zsmul, sub_eq_add_neg]

theorem actual_coordinate_pull_one_fderiv {F : X → X} {A : X → Cov} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) (v w : X) :
    fderiv ℝ (actualCoordinatePullOne F A) x v w =
      fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) +
        A (F x) (fderiv ℝ (fderiv ℝ F) x v w) := by
  have hdF := hF.differentiableAt two_ne_zero
  have hddF := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hA' := hA.hasFDerivAt.comp x hdF.hasFDerivAt
  have hP := (hA'.clm_comp hddF.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => ((A ∘ F) y).comp (fderiv ℝ F y)) x v w = _
  rw [hP]
  change A (F x) (fderiv ℝ (fderiv ℝ F) x v w) +
    fderiv ℝ A (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) = _
  exact add_comm _ _

theorem actual_coordinate_pull_one_differentiable {F : X → X} {A : X → Cov} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) :
    DifferentiableAt ℝ (actualCoordinatePullOne F A) x := by
  exact (hA.comp x (hF.differentiableAt two_ne_zero)).clm_comp
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

theorem actual_coordinate_exterior_pull_one {F : X → X} {A : X → Cov} {x : X}
    (hF : ContDiffAt ℝ 2 F x) (hA : DifferentiableAt ℝ A (F x)) :
    actualCoordinateExterior (actualCoordinatePullOne F A) x =
      actualCoordinatePullTwo F (actualCoordinateExterior A) x := by
  have hs : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_coordinate_exterior_on_slots (actual_coordinate_pull_one_differentiable hF hA),
    actual_coordinate_pull_one_fderiv hF hA, actual_coordinate_pull_one_fderiv hF hA,
    actualCoordinatePullTwo, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    actual_coordinate_exterior_on_slots hA]
  change
    _ = fderiv ℝ A (F x) (fderiv ℝ F x (u 0)) (fderiv ℝ F x (u 1)) -
          fderiv ℝ A (F x) (fderiv ℝ F x (u 1)) (fderiv ℝ F x (u 0))
  rw [hs.eq (u 0) (u 1)]
  ring

theorem actual_coordinate_exterior_sub {A B : X → Cov} {x : X}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    actualCoordinateExterior (fun y => A y - B y) x =
      actualCoordinateExterior A x - actualCoordinateExterior B x := by
  apply ContinuousAlternatingMap.ext
  intro u
  have hd : DifferentiableAt ℝ (fun y => A y - B y) x := hA.sub hB
  rw [actual_coordinate_exterior_on_slots hd,
    ContinuousAlternatingMap.sub_apply, actual_coordinate_exterior_on_slots hA,
    actual_coordinate_exterior_on_slots hB, fderiv_fun_sub hA hB]
  change
    (fderiv ℝ A x (u 0) (u 1) - fderiv ℝ B x (u 0) (u 1)) -
      (fderiv ℝ A x (u 1) (u 0) - fderiv ℝ B x (u 1) (u 0)) = _
  ring

theorem actual_coordinate_pull_one_smooth {F : X → X} {A : X → Cov} {x : X}
    (hF : ContDiffAt ℝ ∞ F x) (hA : ContDiffAt ℝ ∞ A (F x)) :
    ContDiffAt ℝ ∞ (actualCoordinatePullOne F A) x :=
  (hA.comp x hF).clm_comp (hF.fderiv_right (by simp))

#print axioms actual_coordinate_exterior_on_slots
#print axioms actual_coordinate_pull_one_fderiv
#print axioms actual_coordinate_exterior_pull_one
#print axioms actual_coordinate_exterior_sub
#print axioms actual_coordinate_pull_one_smooth
end CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates


import CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
import CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set Metric
open scoped ContDiff BigOperators
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive
open CannasHarness.Chapter28RelativeCornerSymplecticShear

namespace RawActualGlobalRelativePhaseDefect
abbrev V := Fin 2→ℝ

def rawSignedShear : V→L[ℝ]V :=
  ContinuousLinearMap.pi fun i : Fin 2↦if i=1 then
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2↦ℝ) 0 else 0

def rawBasis0 : V := fun i↦if i=0 then 1 else 0
def rawBasis1 : V := fun i↦if i=1 then 1 else 0

/-- Calibration fixes the nonzero sign and does not treat every
compact relative transition as symplectic. -/
theorem raw_signed_shear_value :
    actualMarkedPhaseCurvature rawSignedShear ![rawBasis0,rawBasis1]=1 := by
  rw [actualMarkedPhaseCurvature_apply]
  norm_num [cornerDot,Fin.sum_univ_two,rawSignedShear,rawBasis0,rawBasis1]

/-- A true boundary test on the closed ball: the exact radial
primitive has nonzero native exterior derivative at this point. -/
theorem raw_closed_ball_boundary_native_d :
    let D := closedBall (0:V) 1
    let B := actualMarkedPhaseCurvature rawSignedShear
    let η := actualConvexRadialOneForm (fun _ : V↦B) 0
    extDerivWithin η D rawBasis0 ![rawBasis0,rawBasis1]=1 := by
  dsimp only
  let D := closedBall (0:V) 1
  let B := actualMarkedPhaseCurvature rawSignedShear
  have hc : (0:V)∈D := mem_closedBall_self (by norm_num)
  have hx : rawBasis0∈D := by
    change dist rawBasis0 0≤1
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
    intro i
    fin_cases i <;> norm_num [rawBasis0]
  have hI : (interior D).Nonempty :=
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self zero_lt_one)⟩
  have h := actualConvexRadialOneForm_extDerivWithin D isClosed_closedBall (convex_closedBall _ _)
    hI (fun _ : V↦B) contDiffOn_const (fun y _hy↦by simp [extDerivWithin, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]) 0 rawBasis0 hc hx
  change extDerivWithin (actualConvexRadialOneForm (fun _ : V↦B) 0) D rawBasis0
    ![rawBasis0,rawBasis1]=1
  rw [h]
  exact raw_signed_shear_value

example (D : Set V) (hD : Convex ℝ D) (hInt : (interior D).Nonempty)
    (a : V→Fin 2→Circle) (ha : ∀ k,ContDiffOn ℝ ∞ (fun x=>(a x k:ℂ)) D)
    (x : V) (hx : x∈D) : extDerivWithin (actualRelativePhaseDefect D a) D x=0 :=
  actualRelativePhaseDefect_closed D univ hD hInt isOpen_univ a
    (fun k↦by simpa only [inter_univ] using ha k) x ⟨hx,mem_univ x⟩

example (D : Set V) (hC : IsClosed D) (hD : Convex ℝ D) (hI : (interior D).Nonempty)
    (F : V×ℝ→ℝ) (hF : ContDiffOn ℝ ∞ F (D×ˢ Icc (0:ℝ) 1)) :
    ContDiffOn ℝ ∞ (fun x↦∫t : ℝ in 0..1,F (x,t)) D :=
  actualClosedConvexAverage_contDiffOn D hC hD hI F hF

end RawActualGlobalRelativePhaseDefect

#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualRelativeSpatialDerivative
#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualRelativeSpatialDerivative_smooth
#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualRelativeSpatialDerivative_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualClosedConvexAverage_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualClosedConvexAverage_contDiffOn_nat
#print axioms CannasHarness.Chapter28ActualClosedConvexIntervalAverage.actualClosedConvexAverage_contDiffOn
#print axioms CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive.actualConvexRadialTwoForm_timeFTC
#print axioms CannasHarness.Chapter28ActualClosedConvexTwoFormPrimitive.actualConvexRadialOneForm_extDerivWithin
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualRadialAltEval
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualRadialAlternatize_one_eval
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualRadialAlternatize_two_eval
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualRadialTwoForm_swap
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialPoint
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialPoint_mem
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialPoint_contDiff
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialPoint_hasFDerivAt_x
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialPoint_hasDerivAt_t
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialTwoFormIntegrand
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialOneForm
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialTwoFormIntegrand_smooth
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialOneForm_smooth
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualRadialSpatialDerivative_hasFDerivWithinAt
#print axioms CannasHarness.Chapter28ActualConvexRadialTwoFormData.actualConvexRadialSpatial_eval
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedOneForm
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedOneForm_apply
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseCurvature
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseCurvature_apply
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseCurvature_zero_iff
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedOneForm_extDerivWithin
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseLog
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseLog_apply
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseLog_within_smooth
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.actualMarkedPhaseLog_eq_add
#print axioms CannasHarness.Chapter28ActualMarkedPhaseCurvature.exists_actualMarkedPhaseLocalArgument
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.actualRelativePhaseDefect
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.actualRelativePhaseDefect_apply
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.actualRelativePhaseDefect_smooth
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.actualRelativePhaseDefect_closed
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.actualRelativePhaseDefect_overlap
#print axioms CannasHarness.Chapter28ActualRelativeClosedPhaseDefect.exists_actualGlobalRelativePhaseDefect
#print axioms RawActualGlobalRelativePhaseDefect.raw_signed_shear_value
#print axioms RawActualGlobalRelativePhaseDefect.raw_closed_ball_boundary_native_d

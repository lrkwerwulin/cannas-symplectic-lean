import CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
noncomputable section
open Set
open scoped ContDiff BigOperators
open CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualRelativeClosedPhaseDefect
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28RelativeCornerSymplecticShear
namespace RawActualDefectFreeRelativePhase
abbrev V := Fin 2→ℝ

theorem raw_exponential_wall_native_derivative :
    actualNativePhaseLogWithin (Ici (0:ℝ)) (actualPeriodPhase id) 0=
      ContinuousLinearMap.id ℝ ℝ := by
  have hD := uniqueDiffOn_Ici (0:ℝ) 0 (mem_Ici.mpr (le_refl (0:ℝ)))
  have h := (hasFDerivAt_id (𝕜:=ℝ) (0:ℝ)).hasFDerivWithinAt (s:=Ici 0)
  rw [actualPeriodPhase_logWithin_eq _ _ _ hD h.differentiableWithinAt,h.fderivWithin hD]

def correctionTestLinear : V→L[ℝ]V :=
  ContinuousLinearMap.pi fun i : Fin 2↦if i=1 then
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2↦ℝ) 0 else 0

def correctionTestAxis (i : Fin 2) : V := Pi.single i 1

/-- Actual nonzero defect cancellation sign at an original point of a
closed moment domain. There is no stipulated sign of the exponential. -/
theorem raw_exponential_correction_negative_sign :
    let D := Metric.closedBall (0:V) 1
    let η := fun x↦actualMarkedOneForm (correctionTestLinear x)
    actualRelativePhaseDefect D (actualPeriodCorrectionPhase η) 0
      ![correctionTestAxis 0,correctionTestAxis 1] = -1 := by
  dsimp only
  let D := Metric.closedBall (0:V) 1
  have hx : (0:V)∈D := Metric.mem_closedBall_self (by norm_num)
  have hI : (interior D).Nonempty := ⟨0,interior_maximal Metric.ball_subset_closedBall
    Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
  have hD := uniqueDiffOn_convex (convex_closedBall (0:V) 1) hI 0 hx
  have hη : ContDiffOn ℝ ∞ (fun x↦actualMarkedOneForm (correctionTestLinear x)) D :=
    (actualMarkedOneForm (K:=Fin 2)).contDiff.comp_contDiffOn correctionTestLinear.contDiff.contDiffOn
  rw [actualPeriodCorrectionPhase_curvature D _ hη _ hx hD,
    actualMarkedOneForm_extDerivWithin correctionTestLinear D 0 hD
       correctionTestLinear.differentiableWithinAt,correctionTestLinear.hasFDerivWithinAt.fderivWithin hD]
  change -actualMarkedPhaseCurvature correctionTestLinear
    ![correctionTestAxis 0,correctionTestAxis 1] = -1
  rw [actualMarkedPhaseCurvature_apply]
  norm_num [cornerDot,Fin.sum_univ_two,correctionTestLinear,correctionTestAxis,Pi.single_apply]

example (D : Set V) (η : V→V [⋀^Fin 1]→L[ℝ] ℝ) (hη : ContDiffOn ℝ ∞ η D)
    (x : V) (hx : x∈D) (hD : UniqueDiffWithinAt ℝ D x) :
    actualRelativePhaseDefect D (actualPeriodCorrectionPhase η) x = -extDerivWithin η D x :=
  actualPeriodCorrectionPhase_curvature D η hη x hx hD

example (D : Set V) (hCompact : IsCompact D) (hD : Convex ℝ D) (hInt : (interior D).Nonempty)
    (U : Fin 2→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : D⊆⋃ i,U i)
    (g : Fin 2→Fin 2→V→Fin 2→Circle)
    (hg : ∀ i j k,ContDiffOn ℝ ∞ (fun x=>(g i j x k:ℂ)) ((D∩U i)∩U j))
    (hG : ∀ k i j x,x∈D→x∈U k→x∈U i→x∈U j→g k i x*g i j x=g k j x)
    (hSym : ∀ i j x,x∈D∩(U i∩U j)→∀ u v : V,
      cornerDot v (actualMarkedPhaseLog D (g i j) x u)=cornerDot u (actualMarkedPhaseLog D (g i j) x v)) :
    ∃ b : Fin 2→V→Fin 2→Circle,
      (∀ i k,ContDiffOn ℝ ∞ (fun x=>(b i x k:ℂ)) (D∩U i)) ∧
      (∀ i j x,x∈D∩(U i∩U j)→b j x=g i j x*b i x) ∧
      (∀ i x,x∈D∩U i→actualRelativePhaseDefect D (b i) x=0) :=
  exists_actualDefectFreeRelativePhaseOfCocycle D hCompact hD hInt U hU hCover g hg hG hSym
end RawActualDefectFreeRelativePhase

#print axioms CannasHarness.Chapter28ActualExponentialPhaseLog.actualPeriodPhase
#print axioms CannasHarness.Chapter28ActualExponentialPhaseLog.actualPeriodPhase_complex_smooth
#print axioms CannasHarness.Chapter28ActualExponentialPhaseLog.actualPeriodPhase_logWithin_eq
#print axioms CannasHarness.Chapter28ActualMarkedOneFormCoordinates.actualMarkedOneFormCoordinates
#print axioms CannasHarness.Chapter28ActualMarkedOneFormCoordinates.actualMarkedOneFormCoordinates_inverse
#print axioms CannasHarness.Chapter28ActualMarkedOneFormCoordinates.actualMarkedOneFormCoordinates_contDiffOn
#print axioms CannasHarness.Chapter28ActualMarkedOneFormCoordinates.actualMarkedPeriodPhaseLog_eq
#print axioms CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection.actualPeriodCorrectionPhase
#print axioms CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection.actualPeriodCorrectionPhase_smooth
#print axioms CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection.actualPeriodCorrectionPhase_curvature
#print axioms CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection.exists_actualDefectFreeRelativePhaseCochain
#print axioms CannasHarness.Chapter28ActualRelativePhaseSymplecticCorrection.exists_actualDefectFreeRelativePhaseOfCocycle
#print axioms RawActualDefectFreeRelativePhase.raw_exponential_wall_native_derivative
#print axioms RawActualDefectFreeRelativePhase.raw_exponential_correction_negative_sign

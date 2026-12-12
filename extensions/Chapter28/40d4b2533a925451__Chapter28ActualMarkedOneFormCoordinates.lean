import CannasHarness.Chapter28ActualMarkedPhaseCurvature
import CannasHarness.Chapter28ActualConvexRadialTwoFormData
import CannasHarness.Chapter28ActualExponentialPhaseLog
import Mathlib.LinearAlgebra.StdBasis
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology ContinuousAlternatingMap
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualMarkedOneFormCoordinates
open CannasHarness.Chapter28ActualMarkedPhaseCurvature
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualExponentialPhaseLog
open CannasHarness.Chapter28RelativeCornerSymplecticShear

variable {K : Type} [Fintype K] [DecidableEq K]
local notation "V" => (K→ℝ)
local notation "A₁" => (V [⋀^Fin 1]→L[ℝ] ℝ)

/-- Actual coordinates of a degree-one form on the fixed marking,
by evaluation on the honest real coordinate basis. -/
def actualMarkedOneFormCoordinates (η : A₁) (k : K) : ℝ :=
  η ![Pi.single k (1:ℝ)]

theorem actualMarkedOneFormCoordinates_inverse (η : A₁) :
    actualMarkedOneForm (actualMarkedOneFormCoordinates η)=η := by
  apply ContinuousAlternatingMap.ext
  intro w
  let L := (ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0:Fin 1)).symm η
  have h : ∀ t : Fin 1→V,η t=L (t 0) := by
    intro t
    have he := (ofSubsingletonLIE (𝕜:=ℝ) (E:=V) (F:=ℝ) (0:Fin 1)).apply_symm_apply η
    change ofSubsingleton ℝ V ℝ (0:Fin 1) L=η at he
    exact (congrArg (fun B : A₁↦B t) he).symm
  have hb : (∑ k : K,w 0 k • Pi.single k (1:ℝ))=w 0 := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun ℝ K).sum_repr (w 0)
  calc
    actualMarkedOneForm (actualMarkedOneFormCoordinates η) w =
        ∑ k : K,w 0 k*L (Pi.single k (1:ℝ)) := by
      rw [actualMarkedOneForm_apply]
      simp only [cornerDot,actualMarkedOneFormCoordinates,h, Matrix.cons_val_zero]
    _ = L (∑ k : K,w 0 k • Pi.single k (1:ℝ)) := by rw [_root_.map_sum];simp only [map_smul,smul_eq_mul]
    _ = η w := by rw [hb,h]

theorem actualMarkedOneFormCoordinates_contDiffOn (D : Set V) (η : V→A₁)
    (hη : ContDiffOn ℝ ∞ η D) :
    ContDiffOn ℝ ∞ (fun x↦actualMarkedOneFormCoordinates (η x)) D := by
  apply contDiffOn_pi.mpr
  intro k
  exact (actualRadialAltEval ![Pi.single k (1:ℝ)]).contDiff.comp_contDiffOn hη

omit [DecidableEq K] in
theorem actualMarkedPeriodPhaseLog_eq (D : Set V) (f : V→V) (x : V)
    (hD : UniqueDiffWithinAt ℝ D x) (hf : DifferentiableWithinAt ℝ f D x) :
    actualMarkedPhaseLog D (fun y k↦actualPeriodPhase (fun z↦f z k) y) x=fderivWithin ℝ f D x := by
  apply ContinuousLinearMap.ext
  intro v
  funext k
  let P := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : K↦ℝ) k
  have hF : HasFDerivWithinAt (fun y↦f y k) (P ∘L fderivWithin ℝ f D x) D x :=
    P.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt
  rw [actualMarkedPhaseLog_apply,actualPeriodPhase_logWithin_eq D (fun z↦f z k) x hD
    hF.differentiableWithinAt,hF.fderivWithin hD]
  rfl
end CannasHarness.Chapter28ActualMarkedOneFormCoordinates

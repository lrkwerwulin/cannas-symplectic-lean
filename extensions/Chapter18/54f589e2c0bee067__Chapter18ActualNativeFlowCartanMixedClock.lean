import CannasHarness.Chapter18ActualClockClosedFormCancellation
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! The mixed-slot identity of an actual closed cylinder two-form.
It derives the time derivative of its horizontal coefficients as the
spatial exterior derivative of its literal left clock contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
noncomputable section
open Function
open scoped ContDiff
namespace CannasHarness.Smooth.Ch18ActualFlowPreservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Z" => (ℝ×E)
local notation "Two" => (Z [⋀^Fin 2]→L[ℝ]ℝ)
local notation "OneZ" => (Z [⋀^Fin 1]→L[ℝ]ℝ)
local notation "OneE" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "clock" => ((1,0):Z)
local notation "xslot" => (fun u : E => ((0,u):Z))

/-- The genuine evaluation in the first slot, then restriction to the
spatial factor, bundled as a continuous linear operation. -/
def spatialClockContraction : Two→L[ℝ]OneE :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ OneZ clock).comp ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap)

theorem spatialClockContraction_apply (A : Two) (u : E) :
    spatialClockContraction A ![u] = A ![clock,xslot u] := by
  change A (Matrix.vecCons clock (ContinuousLinearMap.inr ℝ ℝ E ∘ (![u] : Fin 1→E))) =
    A ![clock,xslot u]
  congr 1
  funext i
  fin_cases i <;> rfl

def cylinderClockForm (A : Z→Two) (t : ℝ) : E→OneE :=
  fun x => spatialClockContraction (A (t,x))

/-- This is a derived identity for any differentiable, closed
cylinder two-form, not a Cartan derivative assumption. -/
theorem actual_closed_cylinder_temporal_derivative_eq_spatial_exterior
    (A : Z→Two) (t : ℝ) (x u v : E) (hA : DifferentiableAt ℝ A (t,x))
    (hClosed : extDeriv A (t,x)=0) :
    HasDerivAt (fun r : ℝ => A (r,x) ![xslot u,xslot v])
      (extDeriv (cylinderClockForm A t) x ![u,v]) t := by
  let q : Z := (t,x)
  let C := cylinderClockForm A t
  let j : E→Z := fun y => (t,y)
  have hJ : HasFDerivAt j (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have hCD : DifferentiableAt ℝ C x :=
    (spatialClockContraction (E:=E)).differentiableAt.comp x (hA.comp x hJ.differentiableAt)
  have step (a b : E) :
      fderiv ℝ (fun y => C y ![b]) x a =
        fderiv ℝ (fun z => A z ![clock,xslot b]) q (xslot a) := by
    let f : Z→ℝ := fun z => A z ![clock,xslot b]
    have hf : DifferentiableAt ℝ f q :=
      (ContinuousAlternatingMap.apply ℝ Z ℝ (![clock,xslot b] : Fin 2→Z)).differentiableAt.comp q hA
    have hfJ : (fun y => C y ![b])=f ∘ j := funext (fun y => spatialClockContraction_apply (A (t,y)) b)
    rw [hfJ,(hf.hasFDerivAt.comp x hJ).fderiv]
    rfl
  have hE : extDeriv C x ![u,v] =
      fderiv ℝ (fun y => C y ![v]) x u - fderiv ℝ (fun y => C y ![u]) x v := by
    rw [extDeriv_apply hCD,Fin.sum_univ_two]
    have h0 : (0:Fin 2).removeNth (![u,v] : Fin 2→E) = ![v] := by
      funext i
      fin_cases i
      rfl
    have h1 : (1:Fin 2).removeNth (![u,v] : Fin 2→E) = ![u] := by
      funext i
      fin_cases i
      rfl
    simp only [h0,h1,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,pow_zero,
      pow_one,one_smul,neg_smul,sub_eq_add_neg]
  have hT := actual_spacetime_exterior_on_clock_and_spatial A q hA u v
  rw [hClosed] at hT
  change (0:ℝ)=_ at hT
  have hTime : fderiv ℝ (fun z => A z ![xslot u,xslot v]) q clock=extDeriv C x ![u,v] := by
    rw [hE,step u v,step v u]
    linarith
  let jl : ℝ→Z := fun r => (r,x)
  have hJl : HasDerivAt jl clock t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hD : DifferentiableAt ℝ (fun z => A z ![xslot u,xslot v]) q :=
    (ContinuousAlternatingMap.apply ℝ Z ℝ (![xslot u,xslot v] : Fin 2→Z)).differentiableAt.comp q hA
  have hh := hD.hasFDerivAt.comp_hasDerivAt t hJl
  change HasDerivAt (fun r : ℝ => A (r,x) ![xslot u,xslot v])
    (fderiv ℝ (fun z => A z ![xslot u,xslot v]) q clock) t at hh
  rwa [hTime] at hh

#print axioms spatialClockContraction_apply
#print axioms actual_closed_cylinder_temporal_derivative_eq_spatial_exterior
end CannasHarness.Smooth.Ch18ActualFlowPreservation

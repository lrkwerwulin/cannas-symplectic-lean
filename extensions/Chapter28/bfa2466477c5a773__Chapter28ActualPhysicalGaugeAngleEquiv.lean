import CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Normed.Operator.Banach

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1150000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport

variable {N:Type} [Fintype N]
local notation "D" => CircleProductModel N
local notation "V" => (D→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "Vᵇ" => (V→L[ℝ]ℝ)

/-- Actual continuous double-dual evaluation in finite dimension.
The proof uses the algebraic finite-dimensional double dual with
the genuine unique continuous representative of every covector. -/
theorem actualStockPhysicalDoubleDualEval_bijective :
    Bijective (ContinuousLinearMap.apply ℝ ℝ : D→L[ℝ] Vᵇ) := by
  let e : Module.Dual ℝ D ≃ₗ[ℝ] V := LinearMap.toContinuousLinearMap
  let r := Module.evalEquiv ℝ D
  constructor
  · intro x y h
    apply r.injective
    ext l
    change l x=l y
    have hz := congrArg (fun j:Vᵇ↦j (e l)) h
    exact hz
  · intro j
    let jj : Module.Dual ℝ (Module.Dual ℝ D) := j.toLinearMap.comp e.toLinearMap
    let x := r.symm jj
    refine ⟨x,?_⟩
    ext v
    let u := e.symm v
    have h := Module.apply_evalEquiv_symm_apply ℝ D u jj
    change (e u) x=j (e u) at h
    rw [show e u=v from e.apply_symm_apply v] at h
    exact h

/-- Invert the original *period-one* physical angular covector,
using the exact original native exponential jet with its 2π
calibration, not a chosen uncalibrated torus model. -/
theorem actualOriginalPhysicalAngleCovector_bijective :
    Bijective (actualOriginalPhysicalAngleCovector (N:=N)) :=
  (actualStockPhysicalDoubleDualEval_bijective (N:=N)).comp
    (actualStockPeriodExponentialJet_bijective (K:=N))

set_option backward.isDefEq.respectTransparency true in
def actualOriginalPhysicalAngleEquiv : Vᵃ≃L[ℝ]Vᵇ := by
  let f : Vᵃ→L[ℝ]Vᵇ := actualOriginalPhysicalAngleCovector (N:=N)
  exact ContinuousLinearEquiv.ofBijective (𝕜:=ℝ) (𝕜':=ℝ) (σ:=RingHom.id ℝ) (E:=Vᵃ) (F:=Vᵇ) f
    (LinearMap.ker_eq_bot.mpr (actualOriginalPhysicalAngleCovector_bijective (N:=N)).1)
    (LinearMap.range_eq_top.mpr (actualOriginalPhysicalAngleCovector_bijective (N:=N)).2)

theorem actualOriginalPhysicalAngleEquiv_apply (v:Vᵃ) :
    actualOriginalPhysicalAngleEquiv v=actualOriginalPhysicalAngleCovector v := rfl

theorem actualOriginalPhysicalAngleEquiv_symm_eval (J:Vᵇ) (w:V) :
    w (actualStockPeriodExponentialJet ((actualOriginalPhysicalAngleEquiv (N:=N)).symm J))=J w := by
  have h := congrArg (fun T:Vᵇ↦T w) ((actualOriginalPhysicalAngleEquiv (N:=N)).apply_symm_apply J)
  rw [actualOriginalPhysicalAngleEquiv_apply] at h
  exact h

#print axioms actualStockPhysicalDoubleDualEval_bijective
#print axioms actualOriginalPhysicalAngleCovector_bijective
#print axioms actualOriginalPhysicalAngleEquiv_symm_eval
end CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv

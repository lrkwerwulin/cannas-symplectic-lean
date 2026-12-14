import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

/-! The actual unit-mass one-particle action and Newton equation in
Cannas §19.2 for a genuine smooth harmonic potential. The resting
solution is stationary even though a later module refutes minimality. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped RealInnerProductSpace ContDiff Interval
namespace CannasHarness.Smooth.Ch19LeastAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualHarmonicPotential (x : E) : ℝ := 6 * ‖x‖ ^ 2

def actualHarmonicAction (γ : ℝ → E) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖derivWithin γ (Icc 0 1) t‖ ^ 2 -
    actualHarmonicPotential (γ t)

def actualUnitMassNewton (γ : ℝ → E) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1,
    innerSL ℝ (derivWithin (fun s => derivWithin γ (Icc 0 1) s) (Icc 0 1) t) =
      -fderiv ℝ actualHarmonicPotential (γ t)

def actualRestingPath : ℝ → E := fun _ => 0

theorem actual_harmonic_potential_hasFDerivAt (x : E) :
    HasFDerivAt actualHarmonicPotential ((12 : ℝ) • innerSL ℝ x) x := by
  let D : E →L[ℝ] ℝ := (fderivInnerCLM ℝ (x,x)).comp
    ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))
  have hf : HasFDerivAt (fun y : E => ⟪y,y⟫) D x :=
    (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
  have hmul : HasFDerivAt (fun y : E => 6 * ⟪y,y⟫) ((6 : ℝ) • D) x := hf.const_mul 6
  have he : (fun y : E => 6 * ⟪y,y⟫) = actualHarmonicPotential := by
    funext y
    simp only [actualHarmonicPotential,real_inner_self_eq_norm_sq]
  rw [he] at hmul
  have hD : (6 : ℝ) • D = (12 : ℝ) • innerSL ℝ x := by
    ext u
    simp only [D,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,fderivInnerCLM_apply]
    rw [real_inner_comm u x]
    ring
  rw [← hD]
  exact hmul

theorem actual_resting_path_solves_newton : actualUnitMassNewton (actualRestingPath : ℝ → E) := by
  intro t _
  have h := (actual_harmonic_potential_hasFDerivAt (0 : E)).fderiv
  have hz : fderiv ℝ actualHarmonicPotential (0 : E) = 0 := by simpa only [map_zero,smul_zero] using h
  change innerSL ℝ (derivWithin (fun s =>
    derivWithin (fun _ : ℝ => (0 : E)) (Icc 0 1) s) (Icc 0 1) t) = -fderiv ℝ actualHarmonicPotential 0
  have hv : (fun s : ℝ => derivWithin (fun _ : ℝ => (0 : E)) (Icc 0 1) s) =
      (fun _ : ℝ => (0 : E)) := by
    funext s
    simp only [derivWithin_fun_const,Pi.zero_apply]
  rw [hv]
  simp only [derivWithin_fun_const,Pi.zero_apply,map_zero,hz,neg_zero]

theorem actual_resting_action_zero : actualHarmonicAction (actualRestingPath : ℝ → E) = 0 := by
  change (∫ t in (0 : ℝ)..1, (1/2 : ℝ) * ‖derivWithin (fun _ : ℝ => (0 : E)) (Icc 0 1) t‖^2 -
    actualHarmonicPotential (0 : E)) = 0
  simp [actualHarmonicPotential]

theorem actual_harmonic_action_scales (η : ℝ → E) (ε : ℝ) :
    actualHarmonicAction (fun t => ε • η t) = ε ^ 2 * actualHarmonicAction η := by
  unfold actualHarmonicAction
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [derivWithin_fun_const_smul_field,actualHarmonicPotential,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem actual_resting_action_stationary (η : ℝ → E) :
    HasDerivAt (fun ε : ℝ => actualHarmonicAction (fun t => ε • η t)) 0 0 := by
  have he : (fun ε : ℝ => actualHarmonicAction (fun t => ε • η t)) =
      fun ε : ℝ => ε ^ 2 * actualHarmonicAction η :=
    funext (actual_harmonic_action_scales η)
  rw [he]
  simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (actualHarmonicAction η)

#print axioms actual_harmonic_potential_hasFDerivAt
#print axioms actual_resting_path_solves_newton
#print axioms actual_resting_action_zero
#print axioms actual_harmonic_action_scales
#print axioms actual_resting_action_stationary

end CannasHarness.Smooth.Ch19LeastAction

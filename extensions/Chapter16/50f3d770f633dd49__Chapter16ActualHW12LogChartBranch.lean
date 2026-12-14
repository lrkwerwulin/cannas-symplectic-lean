import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The exact local logarithm in Homework 12(3). The normalized
ratio is near 1 even if the center lies on the negative real axis.
The derivative follows from the actual inverse of the exponential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Filter
open scoped Topology ComplexConjugate

namespace CannasHarness.Ch16HW12Log

variable {n : ℕ}
abbrev HW12ChartCoord (n : ℕ) := Fin (n+1) → ℂ
local notation "V" => HW12ChartCoord n

def hw12Coordinate (j : Fin (n+1)) : V →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) j

def hw12NonzeroFirst (n : ℕ) : Set (HW12ChartCoord n) := {z | z 0 ≠ 0}

theorem hw12NonzeroFirst_open : IsOpen (hw12NonzeroFirst n) :=
  isOpen_ne_fun (hw12Coordinate (0 : Fin (n+1))).continuous continuous_const

def hw12NormalizedRatio (p : V) : V →L[ℂ] ℂ :=
  (p 0)⁻¹ • hw12Coordinate 0

theorem hw12NormalizedRatio_eval (p z : V) : hw12NormalizedRatio p z = z 0 / p 0 := by
  change (p 0)⁻¹ * z 0 = z 0 / p 0
  rw [div_eq_mul_inv,mul_comm]

def hw12LocalLogDomain (p : V) : Set V := hw12NormalizedRatio p ⁻¹' Complex.slitPlane

theorem hw12LocalLogDomain_open (p : V) : IsOpen (hw12LocalLogDomain p) :=
  Complex.isOpen_slitPlane.preimage (hw12NormalizedRatio p).continuous

theorem hw12LocalLogDomain_center (p : V) (hp : p ∈ hw12NonzeroFirst n) :
    p ∈ hw12LocalLogDomain p := by
  change hw12NormalizedRatio p p ∈ Complex.slitPlane
  rw [hw12NormalizedRatio_eval,div_self hp]
  exact Complex.one_mem_slitPlane

theorem hw12LocalLogDomain_nonzero (p z : V) (hz : z ∈ hw12LocalLogDomain p) :
    z ∈ hw12NonzeroFirst n := by
  have h := Complex.slitPlane_ne_zero (show hw12NormalizedRatio p z ∈ Complex.slitPlane from hz)
  rw [hw12NormalizedRatio_eval] at h
  exact fun e => h (by rw [e,zero_div])

def hw12LocalLog (p z : V) : ℂ := Complex.log (p 0) + Complex.log (hw12NormalizedRatio p z)

theorem hw12LocalLog_at_center (p : V) (hp : p ∈ hw12NonzeroFirst n) :
    hw12LocalLog p p = Complex.log (p 0) := by
  rw [hw12LocalLog,hw12NormalizedRatio_eval,div_self hp,Complex.log_one,add_zero]

theorem hw12LocalLog_exp (p z : V) (hp : p ∈ hw12NonzeroFirst n) (hz : z ∈ hw12LocalLogDomain p) :
    Complex.exp (hw12LocalLog p z) = z 0 := by
  have hn := Complex.slitPlane_ne_zero (show hw12NormalizedRatio p z ∈ Complex.slitPlane from hz)
  rw [hw12LocalLog,Complex.exp_add,Complex.exp_log hp,Complex.exp_log hn,hw12NormalizedRatio_eval]
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (show p 0 ≠ 0 from hp)]

theorem hw12LocalLog_real (p z : V) (hp : p ∈ hw12NonzeroFirst n) (hz : z ∈ hw12LocalLogDomain p) :
    (hw12LocalLog p z).re = Real.log ‖z 0‖ := calc
  _ = Real.log (Real.exp (hw12LocalLog p z).re) := (Real.log_exp _).symm
  _ = _ := by rw [← Complex.norm_exp,hw12LocalLog_exp p z hp hz]

theorem hw12PrincipalLog_native_derivative {w : ℂ} (h : w ∈ Complex.slitPlane) :
    HasDerivAt Complex.log w⁻¹ w := by
  have h0 := Complex.slitPlane_ne_zero h
  have hE : HasDerivAt Complex.exp w (Complex.log w) := by
    simpa only [Complex.exp_log h0] using Complex.hasDerivAt_exp (Complex.log w)
  exact Complex.expOpenPartialHomeomorph.hasDerivAt_symm h h0 hE

theorem hw12LocalLog_hasFDerivAt (p z : V) (hp : p ∈ hw12NonzeroFirst n)
    (hz : z ∈ hw12LocalLogDomain p) :
    HasFDerivAt (hw12LocalLog p) ((z 0)⁻¹ • hw12Coordinate 0) z := by
  have h0 : z 0 ≠ 0 := hw12LocalLogDomain_nonzero p z hz
  have h1 := (hw12PrincipalLog_native_derivative
    (show hw12NormalizedRatio p z ∈ Complex.slitPlane from hz)).comp_hasFDerivAt z
    (hw12NormalizedRatio p).hasFDerivAt
  have h2 := h1.const_add (Complex.log (p 0))
  have he : ((hw12NormalizedRatio p z)⁻¹ • hw12NormalizedRatio p) =
      (z 0)⁻¹ • hw12Coordinate 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hw12NormalizedRatio_eval]
    change (z 0 / p 0)⁻¹ * ((p 0)⁻¹ * v 0) = (z 0)⁻¹ * v 0
    field_simp [show p 0 ≠ 0 from hp]
  rwa [he] at h2

/-- The exact real log term in the printed change of potentials. -/
def hw12RealLogCorrection (z : V) : ℝ := Real.log (1 / ‖z 0‖ ^ 2)

theorem hw12RealLogCorrection_eval (z : V) :
    hw12RealLogCorrection z = -2 * Real.log ‖z 0‖ := by
  rw [hw12RealLogCorrection,one_div,Real.log_inv,Real.log_pow]
  norm_num [neg_mul]

theorem hw12LiteralHolomorphicAndConjugate (p z : V) (hp : p ∈ hw12NonzeroFirst n)
    (hz : z ∈ hw12LocalLogDomain p) :
    (hw12RealLogCorrection z : ℂ) = -hw12LocalLog p z + conj (-hw12LocalLog p z) := by
  rw [Complex.add_conj,Complex.neg_re,hw12LocalLog_real p z hp hz,hw12RealLogCorrection_eval]
  congr 1
  ring

def hw12RealLogCorrectionDerivative (z : V) : V →L[ℝ] ℝ :=
  (-2 : ℝ) • Complex.reCLM.comp ((((z 0)⁻¹ • hw12Coordinate 0) : V →L[ℂ] ℂ).restrictScalars ℝ)

theorem hw12RealLogCorrection_hasFDerivAt (z : V) (hz : z ∈ hw12NonzeroFirst n) :
    HasFDerivAt hw12RealLogCorrection (hw12RealLogCorrectionDerivative z) z := by
  have hd := (hw12LocalLog_hasFDerivAt z z hz (hw12LocalLogDomain_center z hz)).restrictScalars ℝ
  have hr := Complex.reCLM.hasFDerivAt.comp z hd
  have hs := hr.const_mul (-2 : ℝ)
  have he : (fun x => (-2 : ℝ) * (hw12LocalLog z x).re) =ᶠ[𝓝 z] hw12RealLogCorrection :=
    Filter.eventually_of_mem ((hw12LocalLogDomain_open z).mem_nhds (hw12LocalLogDomain_center z hz))
      (fun x hx => by
        change (-2 : ℝ) * (hw12LocalLog z x).re = hw12RealLogCorrection x
        rw [hw12LocalLog_real z x hz hx,hw12RealLogCorrection_eval])
  exact he.hasFDerivAt_iff.mp hs

theorem hw12RealLogCorrection_fderiv_value (z v : V) (hz : z ∈ hw12NonzeroFirst n) :
    fderiv ℝ hw12RealLogCorrection z v = -2 * (v 0 / z 0).re := by
  rw [(hw12RealLogCorrection_hasFDerivAt z hz).fderiv]
  change (-2 : ℝ) * ((z 0)⁻¹ * v 0).re = _
  rw [div_eq_inv_mul]

#print axioms hw12NonzeroFirst_open
#print axioms hw12NormalizedRatio_eval
#print axioms hw12LocalLogDomain_open
#print axioms hw12LocalLogDomain_center
#print axioms hw12LocalLogDomain_nonzero
#print axioms hw12LocalLog_at_center
#print axioms hw12LocalLog_exp
#print axioms hw12LocalLog_real
#print axioms hw12PrincipalLog_native_derivative
#print axioms hw12LocalLog_hasFDerivAt
#print axioms hw12RealLogCorrection_eval
#print axioms hw12LiteralHolomorphicAndConjugate
#print axioms hw12RealLogCorrection_hasFDerivAt
#print axioms hw12RealLogCorrection_fderiv_value

end CannasHarness.Ch16HW12Log

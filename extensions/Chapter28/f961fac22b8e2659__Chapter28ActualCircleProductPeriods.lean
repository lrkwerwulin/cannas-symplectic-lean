import CannasHarness.Chapter28CircleProductOpenImage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Literal product Circle exponential, exact 2π periods and true
ambient Im-coordinate initial derivative. No chosen period lattice. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualCircleProductPeriods
open CannasHarness.Chapter28CircleProductOpenImage
variable {n : ℕ}

def nativeCircleProductExp (x : Fin n→ℝ) : Fin n→Circle := fun i ↦ Circle.exp (x i)

theorem nativeCircleProductExp_continuous : Continuous (nativeCircleProductExp (n := n)) :=
  continuous_pi (fun i ↦ Circle.exp.continuous.comp (continuous_apply i))

theorem nativeCircleProductExp_zero : nativeCircleProductExp (0 : Fin n→ℝ)=1 := by
  funext i
  exact Circle.exp_zero

theorem nativeCircleProductExp_add (x y : Fin n→ℝ) :
    nativeCircleProductExp (x+y)=nativeCircleProductExp x*nativeCircleProductExp y := by
  funext i
  exact Circle.exp_add (x i) (y i)

theorem nativeCircleProductExp_one_iff (x : Fin n→ℝ) :
    nativeCircleProductExp x=1 ↔ ∃m : Fin n→ℤ,∀i,x i=(2*Real.pi)*(m i : ℝ) := by
  classical
  constructor
  · intro h
    have hi (i : Fin n) : ∃m : ℤ,x i=(2*Real.pi)*(m : ℝ) := by
      have he : Circle.exp (x i)=1 := congrFun h i
      obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp he
      exact ⟨m,by simpa only [mul_comm] using hm⟩
    choose m hm using hi
    exact ⟨m,hm⟩
  · rintro ⟨m,hm⟩
    funext i
    change Circle.exp (x i)=1
    rw [hm i]
    exact Circle.exp_two_pi_mul_int (m i)

theorem nativeCircleProductImag_exp (x : Fin n→ℝ) :
    nativeCircleProductImag (nativeCircleProductExp x)=fun i ↦ Real.sin (x i) := by
  funext i
  change (Complex.exp ((x i : ℂ)*Complex.I)).im=Real.sin (x i)
  exact Complex.exp_ofReal_mul_I_im (x i)

theorem nativeCircleProductImag_exp_smooth :
    ContDiff ℝ ∞ (fun x : Fin n→ℝ ↦ nativeCircleProductImag (nativeCircleProductExp x)) := by
  simp only [nativeCircleProductImag_exp]
  exact contDiff_pi.mpr (fun i ↦ Real.contDiff_sin.comp (contDiff_apply ℝ ℝ i))

theorem nativeCircleProductImag_exp_hasFDerivAt :
    HasFDerivAt (fun x : Fin n→ℝ ↦ nativeCircleProductImag (nativeCircleProductExp x))
      (ContinuousLinearMap.id ℝ (Fin n→ℝ)) 0 := by
  simp only [nativeCircleProductImag_exp]
  have hI : (ContinuousLinearMap.pi (fun i : Fin n ↦ (ContinuousLinearMap.proj i : (Fin n→ℝ)→L[ℝ]ℝ)))=ContinuousLinearMap.id ℝ (Fin n→ℝ) := by
    ext x i
    rfl
  rw [← hI]
  apply hasFDerivAt_pi.mpr
  intro i
  convert! (Real.hasDerivAt_sin (0 : ℝ)).hasFDerivAt.comp 0
    ((ContinuousLinearMap.proj i : (Fin n→ℝ)→L[ℝ]ℝ).hasFDerivAt) using 1
  ext x
  simp

end CannasHarness.Chapter28ActualCircleProductPeriods

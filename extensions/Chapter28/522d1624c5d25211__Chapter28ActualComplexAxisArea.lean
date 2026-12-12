import CannasHarness.Chapter28ActualConvexRadialTwoFormData
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.Chapter28ActualComplexAxisArea
open CannasHarness.Chapter28ActualConvexRadialTwoFormData

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

/-- The restriction of a true alternating tensor by an actual complex
axis, read as a real bilinear form. No rank or normal form assumption. -/
def actualAxisBilin (A:A₂) (e:ℂ→L[ℝ]E) : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v↦curryLeft A (e u) ![e v])
    (by
      intro u v w
      rw [map_add,map_add]
      rfl)
    (by
      intro s u v
      rw [map_smul,map_smul]
      rfl)
    (by
      intro u v w
      change (curryLeft (curryLeft A (e u)) (e (v+w))) ![]=
        (curryLeft (curryLeft A (e u)) (e v)) ![]+(curryLeft (curryLeft A (e u)) (e w)) ![]
      rw [map_add,map_add]
      rfl)
    (by
      intro s u v
      change (curryLeft (curryLeft A (e u)) (e (s•v))) ![]=
        s•((curryLeft (curryLeft A (e u)) (e v)) ![])
      rw [map_smul,map_smul]
      rfl)

@[simp] theorem actualAxisBilin_eval (A:A₂) (e:ℂ→L[ℝ]E) (u v:ℂ) :
    actualAxisBilin A e u v=A ![e u,e v] := rfl

/-- Exact orientation of the true fundamental rotation against the
outward radial vector, including zero and every real scale. -/
theorem actualComplexAxis_rotated_radial (A:A₂) (e:ℂ→L[ℝ]E) (z:ℂ) :
    A ![e (Complex.I*z),e z]=-Complex.normSq z*A ![e 1,e Complex.I] := by
  let B := actualAxisBilin A e
  have h01 : B Complex.I 1=-B 1 Complex.I := by
    simp only [B,actualAxisBilin_eval]
    exact actualRadialTwoForm_swap A (e 1) (e Complex.I)
  have h00 : B 1 1=0 :=
    A.map_eq_zero_of_eq ![e 1,e 1] (i:=0) (j:=1) rfl Fin.zero_ne_one
  have h11 : B Complex.I Complex.I=0 :=
    A.map_eq_zero_of_eq ![e Complex.I,e Complex.I] (i:=0) (j:=1) rfl Fin.zero_ne_one
  have hz (v:ℂ) : v=v.re•(1:ℂ)+v.im•Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im v).symm
  have h := congrArg₂ (fun u v:ℂ↦B u v) (hz (Complex.I*z)) (hz z)
  change B (Complex.I*z) z=-Complex.normSq z*B 1 Complex.I
  rw [h]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,
    zero_sub,zero_add,h00,h11,h01,Complex.normSq_apply]
  ring

/-- The quantitative Hamiltonian sign on a true complex line,
where the rotation rate and the radial scale are literal real numbers. -/
theorem actualComplexAxis_scaled_rotation (A:A₂) (e:ℂ→L[ℝ]E) (k t:ℝ) (z:ℂ) :
    A ![k•e (Complex.I*(t•z)),e z]=-(k*t*(A ![e 1,e Complex.I]))*Complex.normSq z := by
  have h : Complex.I*(t•z)=t•(Complex.I*z) := by
    simp only [Complex.real_smul]
    ring
  rw [h,map_smul,←smul_assoc]
  change (curryLeft A ((k*t)•e (Complex.I*z))) ![e z]=_
  rw [map_smul]
  change (k*t)*(A ![e (Complex.I*z),e z])=_
  rw [actualComplexAxis_rotated_radial]
  ring

#print axioms actualComplexAxis_rotated_radial
#print axioms actualComplexAxis_scaled_rotation
end CannasHarness.Chapter28ActualComplexAxisArea

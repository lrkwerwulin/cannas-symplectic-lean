import CannasHarness.Chapter26ActualSO2LieAtlas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The genuine infinitesimal matrix rotation has its actual displayed
nonzero first-column derivative on the transported matrix atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Manifold Matrix
open Function
namespace CannasHarness.Smooth.Ch26Orthogonal

attribute [local instance] actualSO2Atlas actualSO2Manifold
local notation "ID" => 𝓘(ℝ,SO2Model)
local notation "IR" => 𝓘(ℝ,ℝ)

def actualSO2RotationCurve (t : ℝ) : ActualSO2 := rotationSO2 (Circle.exp t)

theorem actualSO2RotationCurve_smooth : ContMDiff IR ID ∞ actualSO2RotationCurve :=
  actualSO2_fromCircle_smooth.comp contMDiff_circleExp

theorem actualSO2RotationCurve_at_zero : actualSO2RotationCurve 0 = 1 := by
  change actualCircleSO2MulEquiv (Circle.exp 0) = 1
  rw [Circle.exp_zero,map_one]

private theorem actualSO2RotationCurve_entry (t : ℝ) :
    (actualSO2RotationCurve t : Mat2) 1 0 = Real.sin t := by
  change ((Circle.exp t : Circle) : ℂ).im = _
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp [←Complex.ofReal_sin]

theorem actualSO2Rotation_positive_entry_smooth :
    ContMDiff ID IR ∞ (fun A : ActualSO2 => (A : Mat2) 1 0) := by
  letI := finrank_real_complex_fact'
  have hCircle : ContMDiff ID 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  exact Complex.imCLM.contMDiff.comp (hCircle.comp actualSO2_toCircle_smooth)

theorem actualSO2Rotation_actual_tangent_nonzero :
    let V := mfderiv IR ID actualSO2RotationCurve 0 (1:ℝ)
    mfderiv ID IR (fun A : ActualSO2 => (A : Mat2) 1 0) 1 V = (1:ℝ) := by
  let f : ActualSO2 → ℝ := fun A => (A : Mat2) 1 0
  have he : f ∘ actualSO2RotationCurve = Real.sin := funext actualSO2RotationCurve_entry
  have h := mfderiv_comp (I' := ID) (x := (0:ℝ))
    (actualSO2Rotation_positive_entry_smooth.mdifferentiableAt (x := actualSO2RotationCurve 0) (by simp))
    (actualSO2RotationCurve_smooth.mdifferentiableAt (by simp))
  rw [he,actualSO2RotationCurve_at_zero,mfderiv_eq_fderiv] at h
  have hs : fderiv ℝ Real.sin 0 1 = 1 := by
    rw [(Real.hasDerivAt_sin 0).hasFDerivAt.fderiv]
    simp
  exact (DFunLike.congr_fun h (1:ℝ)).symm.trans hs

#print axioms actualSO2RotationCurve_smooth
#print axioms actualSO2Rotation_actual_tangent_nonzero
end CannasHarness.Smooth.Ch26Orthogonal

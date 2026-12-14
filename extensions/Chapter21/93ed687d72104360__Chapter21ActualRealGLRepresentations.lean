import CannasHarness.Chapter21ActualRealGLCoadjointTrace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
Cannas da Silva §21.5, PDF p139 (printed p131), b004–b006.
On the actual previously installed real GL(n) atlas, the native
conjugation derivative and its inverse-dual are genuine smooth
left representations. The targets are the units of the ordinary
continuous linear endomorphism rings, with composition as product.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealGLRepresentations
open CannasHarness.Chapter21ActualRealMatrixAdjoint
open CannasHarness.Chapter21ActualRealGLLieGroup
open CannasHarness.Chapter21ActualRealGLCoadjointTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ,M)
local notation "ID" => 𝓘(ℝ,D)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

theorem actualGLAdjoint_one : literalGLAdjoint (1 : G) = 1 := by
  ext Y : 1
  change literalGLAdjoint (1 : G) Y = Y
  simp [literalGLAdjoint_eq_matrix]

/-- First operator identity in the original §21.5 Exercise. -/
theorem actualGLAdjoint_mul (g h : G) :
    literalGLAdjoint (g * h) = literalGLAdjoint g * literalGLAdjoint h := by
  ext Y : 1
  change literalGLAdjoint (g * h) Y = literalGLAdjoint g (literalGLAdjoint h Y)
  simp only [literalGLAdjoint_eq_matrix, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem actualGLCoadjoint_one : literalGLCoadjoint (1 : G) = 1 := by
  ext ξ Y
  change literalGLCoadjoint (1 : G) ξ Y = ξ Y
  simp [literalGLCoadjoint_eval]

/-- Second operator identity in the original Exercise: the inverse
reverses the order again after precomposition reverses it. -/
theorem actualGLCoadjoint_mul (g h : G) :
    literalGLCoadjoint (g * h) = literalGLCoadjoint g * literalGLCoadjoint h := by
  ext ξ Y
  change literalGLCoadjoint (g * h) ξ Y =
    literalGLCoadjoint g (literalGLCoadjoint h ξ) Y
  simp only [literalGLCoadjoint_eval, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- The coordinate-free composition identity, with the actual derivative as operator. -/
def actualGLAdjointRepresentation : G →* (M →L[ℝ] M)ˣ where
  toFun g :=
    { val := literalGLAdjoint g
      inv := literalGLAdjoint g⁻¹
      val_inv := by rw [← actualGLAdjoint_mul, mul_inv_cancel, actualGLAdjoint_one]
      inv_val := by rw [← actualGLAdjoint_mul, inv_mul_cancel, actualGLAdjoint_one] }
  map_one' := Units.ext actualGLAdjoint_one
  map_mul' g h := Units.ext (actualGLAdjoint_mul g h)

/-- The book's left representation into the real continuous dual's
actual general linear group, with explicit continuous inverse. -/
def actualGLCoadjointRepresentation : G →* (D →L[ℝ] D)ˣ where
  toFun g :=
    { val := literalGLCoadjoint g
      inv := literalGLCoadjoint g⁻¹
      val_inv := by rw [← actualGLCoadjoint_mul, mul_inv_cancel, actualGLCoadjoint_one]
      inv_val := by rw [← actualGLCoadjoint_mul, inv_mul_cancel, actualGLCoadjoint_one] }
  map_one' := Units.ext actualGLCoadjoint_one
  map_mul' g h := Units.ext (actualGLCoadjoint_mul g h)

theorem actualGLAdjointRepresentation_val (g : G) :
    (actualGLAdjointRepresentation g).val = literalGLAdjoint g := rfl

theorem actualGLCoadjointRepresentation_val (g : G) :
    (actualGLCoadjointRepresentation g).val = literalGLCoadjoint g := rfl

theorem actualGLAdjoint_operator_smooth :
    ContMDiff IM 𝓘(ℝ,M →L[ℝ] M) ∞ (literalGLAdjoint (ι := ι)) := by
  have hi : ContMDiff IM IM ∞ (fun g : G => (g⁻¹ : G).val) :=
    nativeGL_smooth_inclusion.comp nativeGL_smooth_inv
  have hr : ContMDiff IM 𝓘(ℝ,M →L[ℝ] M) ∞
      (fun g : G => (ContinuousLinearMap.mul ℝ M).flip (g⁻¹ : G).val) :=
    (ContinuousLinearMap.mul ℝ M).flip.contMDiff.comp hi
  have hl : ContMDiff IM 𝓘(ℝ,M →L[ℝ] M) ∞
      (fun g : G => ContinuousLinearMap.mul ℝ M (g : M)) :=
    (ContinuousLinearMap.mul ℝ M).contMDiff.comp nativeGL_smooth_inclusion
  convert hr.clm_comp hl using 1
  funext g
  ext Y : 1
  exact literalGLAdjoint_eq_matrix g Y

/-- Smoothness is in operator norm, not just smoothness when tested
against a fixed point of the continuous dual. -/
theorem actualGLCoadjoint_operator_smooth :
    ContMDiff IM 𝓘(ℝ,D →L[ℝ] D) ∞ (literalGLCoadjoint (ι := ι)) := by
  have h := (actualGLAdjoint_operator_smooth (ι := ι)).comp
    (nativeGL_smooth_inv (ι := ι))
  have he : literalGLCoadjoint (ι := ι) =
      (fun g : G => (literalGLAdjoint g⁻¹).precomp ℝ) := by
    funext g
    ext ξ Y
    rfl
  rw [he]
  exact h.clm_precomp

theorem actualGLAdjoint_joint_smooth :
    ContMDiff ((IM).prod IM) IM ∞ (fun p : G × M => literalGLAdjoint p.1 p.2) :=
  ((actualGLAdjoint_operator_smooth (ι := ι)).comp contMDiff_fst).clm_apply contMDiff_snd

theorem actualGLCoadjoint_joint_smooth :
    ContMDiff ((IM).prod ID) ID ∞ (fun p : G × D => literalGLCoadjoint p.1 p.2) :=
  ((actualGLCoadjoint_operator_smooth (ι := ι)).comp contMDiff_fst).clm_apply contMDiff_snd

/-- Precomposing by the derivative without the inverse has the opposite
composition convention, as noted explicitly in the text. -/
theorem actualGLDirectDual_reverse_order (g h : G) (ξ : D) (Y : M) :
    ξ (literalGLAdjoint (g * h) Y) =
      (ξ.comp (literalGLAdjoint g)) (literalGLAdjoint h Y) := by
  rw [actualGLAdjoint_mul]
  rfl

#print axioms actualGLAdjoint_mul
#print axioms actualGLCoadjoint_mul
#print axioms actualGLAdjointRepresentation
#print axioms actualGLCoadjointRepresentation
#print axioms actualGLAdjoint_operator_smooth
#print axioms actualGLCoadjoint_operator_smooth
#print axioms actualGLAdjoint_joint_smooth
#print axioms actualGLCoadjoint_joint_smooth
#print axioms actualGLDirectDual_reverse_order
end CannasHarness.Chapter21ActualRealGLRepresentations

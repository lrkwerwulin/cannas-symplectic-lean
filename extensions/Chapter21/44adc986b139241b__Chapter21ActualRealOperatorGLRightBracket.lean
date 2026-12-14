import CannasHarness.Chapter21ActualRealOperatorGLRightTranslation
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Cannas da Silva §21.5, original p138 b006–b007, beside §21.3 Definition
21.4 (p136 b007). The originally mentioned right-invariant analogue
has the opposite sign on the actual real operator group: with the
native bracket convention DW(X) − DX(W), the fields obtained by
differentiating right multiplication satisfy
[Xᴿ,Yᴿ](g) = (YX−XY)g. This concrete sign is supplementary, not a
second proof of the printed left-invariant Lie algebra result.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Module
open scoped Manifold ContDiff

namespace CannasHarness.Chapter21ActualRealOperatorGLRightBracket

open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup
  Chapter21ActualRealOperatorGLAdjoint Chapter21ActualRealOperatorGLRightTranslation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "UG" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

private local instance operatorEndComplete : CompleteSpace A :=
  FiniteDimensional.complete ℝ A

/-- The ambient model field is linear in the base operator, on the left
by the fixed evaluation vector. -/
private def ambientRightField (X : A) (a : A) : TangentSpace IA a := X * a

omit [FiniteDimensional ℝ V] in
private theorem ambientRightField_smooth (X : A) :
    ContMDiff IA (IA).tangent ∞
      (fun a : A => (⟨a, ambientRightField X a⟩ : TangentBundle IA A)) := by
  exact (contMDiff_vectorSpace_iff_contDiff (V := ambientRightField X)).mpr
    (ContinuousLinearMap.mul ℝ A X).contDiff

private theorem ambientPullback_rightChart (b : Basis ι ℝ V)
    (Z : (a : A) → TangentSpace IA a) (g : UG) :
    letI := operatorGLChartedSpace b
    VectorField.mpullback IA IA (fun u : UG => u.val) Z g = Z g.val := by
  letI := operatorGLChartedSpace b
  rw [VectorField.mpullback_apply]
  change (mfderiv IA IA ((↑) : UG → A) g : A →L[ℝ] A).inverse (Z g.val : A) = (Z g.val : A)
  calc
    _ = (ContinuousLinearMap.id ℝ A).inverse (Z g.val : A) :=
      congrArg (fun L : A →L[ℝ] A => L.inverse (Z g.val : A))
        (actualOperatorGL_val_mfderiv b g)
    _ = (Z g.val : A) :=
      DFunLike.congr_fun (ContinuousLinearMap.inverse_id (R := ℝ) (M := A)) (Z g.val)

private theorem actualRightField_pullback (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    VectorField.mpullback IA IA (fun u : UG => u.val) (ambientRightField X) =
      actualRightField b X := by
  letI := operatorGLChartedSpace b
  funext g
  rw [ambientPullback_rightChart b, actualRightField_apply]
  rfl

/-- These are smooth sections of the tangent bundle of the same native
operator-unit atlas, not merely operator-valued functions. -/
theorem actualRightField_tangent_smooth (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    letI : IsManifold IA ∞ UG := operatorGL_isManifold b
    ContMDiff IA (IA).tangent ∞
      (fun g : UG => (⟨g, actualRightField b X g⟩ : TangentBundle IA UG)) := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ UG := operatorGL_isManifold b
  rw [← actualRightField_pullback b X]
  have hi (g : UG) : (mfderiv IA IA ((↑) : UG → A) g).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ A, (actualOperatorGL_val_mfderiv b g).symm⟩
  exact (ambientRightField_smooth X).mpullback_vectorField
    (nativeOperatorGL_smooth_val b) hi (by simp)

omit [FiniteDimensional ℝ V] in
private theorem ambientRightField_bracket (X Y a : A) :
    VectorField.mlieBracket IA (ambientRightField X) (ambientRightField Y) a =
      (Y * X - X * Y) * a := by
  rw [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
  let L (Z : A) : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A Z
  change fderiv ℝ (L Y : A → A) a (X * a) - fderiv ℝ (L X : A → A) a (Y * a) =
    (Y * X - X * Y) * a
  rw [(L Y).fderiv, (L X).fderiv]
  change Y * (X * a) - X * (Y * a) = (Y * X - X * Y) * a
  rw [sub_mul, mul_assoc, mul_assoc]

/-- Actual native bracket on every point of the original operator group.
The sign comes from the differential in the original atlas. -/
theorem actualRightField_mlieBracket (b : Basis ι ℝ V) (X Y : A) (g : UG) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (actualRightField b X) (actualRightField b Y) g =
      actualRightField b (Y * X - X * Y) g := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ UG := operatorGL_isManifold b
  letI : IsManifold IA (minSmoothness ℝ 2) UG := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let j : UG → A := fun u => u.val
  have hj : ContMDiffAt IA IA ∞ j g := (nativeOperatorGL_smooth_val b).contMDiffAt
  have hh := VectorField.mpullback_mlieBracket (I := IA) (I' := IA)
    (V := ambientRightField X) (W := ambientRightField Y) (f := j) (x₀ := g)
    ((ambientRightField_smooth X).contMDiffAt.mdifferentiableAt (by simp))
    ((ambientRightField_smooth Y).contMDiffAt.mdifferentiableAt (by simp))
    hj (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  change VectorField.mpullback IA IA (fun u : UG => u.val)
      (VectorField.mlieBracket IA (ambientRightField X) (ambientRightField Y)) g =
    VectorField.mlieBracket IA
      (VectorField.mpullback IA IA (fun u : UG => u.val) (ambientRightField X))
      (VectorField.mpullback IA IA (fun u : UG => u.val) (ambientRightField Y)) g at hh
  rw [ambientPullback_rightChart b, actualRightField_pullback b X,
    actualRightField_pullback b Y, ambientRightField_bracket] at hh
  rw [← hh, actualRightField_apply]

/-- Evaluation of the genuine bracket at the unit is the negative of
the commutator, with the order displayed explicitly. -/
theorem actualRightField_mlieBracket_one (b : Basis ι ℝ V) (X Y : A) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (actualRightField b X) (actualRightField b Y) (1 : UG) =
      Y * X - X * Y := by
  letI := operatorGLChartedSpace b
  rw [actualRightField_mlieBracket b, actualRightField_at_one]

theorem actualRightField_bracket_neg_commutator (b : Basis ι ℝ V) (X Y : A) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (actualRightField b X) (actualRightField b Y) =
      fun g => -actualRightField b (X * Y - Y * X) g := by
  letI := operatorGLChartedSpace b
  funext g
  rw [actualRightField_mlieBracket b, actualRightField_apply, actualRightField_apply]
  change (Y * X - X * Y) * g.val = -((X * Y - Y * X) * g.val)
  rw [← neg_mul, neg_sub]

#print axioms actualRightField_tangent_smooth
#print axioms actualRightField_mlieBracket
#print axioms actualRightField_mlieBracket_one
#print axioms actualRightField_bracket_neg_commutator

end CannasHarness.Chapter21ActualRealOperatorGLRightBracket

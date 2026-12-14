import CannasHarness.Chapter21ActualRealOperatorGLExpAdjoint
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
Cannas da Silva §21.5, PDF p138 b006–b008 and p139 b002: the Lie
bracket of actual left-invariant fields on the literal real operator group.
The stock manifold bracket uses the convention DW(X) − DX(W).
Here left translation is differentiated on the accepted native unit atlas,
and the bracket is not defined to be the algebraic commutator.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLLeftBracket

open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup
  Chapter21ActualRealOperatorGLAdjoint Chapter21ActualRealOperatorGLExpAdjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

private local instance operatorEndComplete : CompleteSpace A :=
  FiniteDimensional.complete ℝ A

theorem actualLeftTranslation_smooth (b : Basis ι ℝ V) (g : U) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IA ∞ (fun h : U => g * h) := by
  letI := operatorGLChartedSpace b
  exact (nativeOperatorGL_smooth_mul b).comp (contMDiff_const.prodMk contMDiff_id)

theorem actualLeftTranslation_mfderiv (b : Basis ι ℝ V) (g h : U) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (fun a : U => g * a) h = ContinuousLinearMap.mul ℝ A g.val := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  let j : U → A := fun a => a.val
  let f : U → U := fun a => g * a
  let L := ContinuousLinearMap.mul ℝ A g.val
  have hj (a : U) : MDifferentiableAt IA IA j a :=
    (nativeOperatorGL_smooth_val b).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IA IA f h :=
    (actualLeftTranslation_smooth b g).contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp (f := f) (g := j) h (hj (f h)) hf
  have hL : ContMDiff IA IA ∞ (L : A → A) := L.contMDiff
  have h₂ := mfderiv_comp (f := j) (g := (L : A → A)) h
    (hL.contMDiffAt.mdifferentiableAt (by simp)) (hj h)
  have he : j ∘ f = (L : A → A) ∘ j := rfl
  rw [he] at h₁
  have hh := h₁.symm.trans h₂
  change (mfderiv IA IA ((↑) : U → A) (f h)).comp (mfderiv IA IA f h) =
    (mfderiv IA IA (L : A → A) (j h)).comp (mfderiv IA IA ((↑) : U → A) h) at hh
  rw [actualOperatorGL_val_mfderiv b (f h), actualOperatorGL_val_mfderiv b h, L.mfderiv_eq] at hh
  change (ContinuousLinearMap.id ℝ A).comp (mfderiv IA IA f h : A →L[ℝ] A) =
    L.comp (ContinuousLinearMap.id ℝ A) at hh
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hh

/-- The actual vector at g is the native differential of L_g applied
to the prescribed vector at the identity. -/
def actualLeftField (b : Basis ι ℝ V) (X : A) (g : U) :
    letI := operatorGLChartedSpace b
    TangentSpace IA g :=
  letI := operatorGLChartedSpace b
  mfderiv IA IA (fun h : U => g * h) (1 : U) X

theorem actualLeftField_apply (b : Basis ι ℝ V) (X : A) (g : U) :
    actualLeftField b X g = g.val * X := by
  unfold actualLeftField
  rw [actualLeftTranslation_mfderiv b g 1]
  rfl

theorem actualLeftField_at_one (b : Basis ι ℝ V) (X : A) :
    actualLeftField b X (1 : U) = X := by
  rw [actualLeftField_apply]
  exact one_mul X

theorem actualLeftField_leftInvariant (b : Basis ι ℝ V) (X : A) (g h : U) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (fun a : U => g * a) h (actualLeftField b X h) =
      actualLeftField b X (g * h) := by
  letI := operatorGLChartedSpace b
  rw [actualLeftTranslation_mfderiv b g h, actualLeftField_apply, actualLeftField_apply]
  change g.val * (h.val * X) = (g.val * h.val) * X
  exact (mul_assoc _ _ _).symm

private def ambientLeftField (X : A) (a : A) : TangentSpace IA a := a * X

omit [FiniteDimensional ℝ V] in
private theorem ambientLeftField_smooth (X : A) :
    ContMDiff IA (IA).tangent ∞ (fun a : A => (⟨a, ambientLeftField X a⟩ : TangentBundle IA A)) := by
  exact (contMDiff_vectorSpace_iff_contDiff (V := ambientLeftField X)).mpr
    ((ContinuousLinearMap.mul ℝ A).flip X).contDiff

private theorem ambientField_pullback (b : Basis ι ℝ V)
    (Z : (a : A) → TangentSpace IA a) (g : U) :
    letI := operatorGLChartedSpace b
    VectorField.mpullback IA IA (fun u : U => u.val) Z g = Z g.val := by
  letI := operatorGLChartedSpace b
  rw [VectorField.mpullback_apply]
  change (mfderiv IA IA ((↑) : U → A) g : A →L[ℝ] A).inverse (Z g.val : A) = (Z g.val : A)
  calc
    _ = (ContinuousLinearMap.id ℝ A).inverse (Z g.val : A) :=
      congrArg (fun L : A →L[ℝ] A => L.inverse (Z g.val : A))
        (actualOperatorGL_val_mfderiv b g)
    _ = (Z g.val : A) :=
      DFunLike.congr_fun (ContinuousLinearMap.inverse_id (R := ℝ) (M := A)) (Z g.val)

private theorem actualLeftField_pullback (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    VectorField.mpullback IA IA (fun u : U => u.val) (ambientLeftField X) =
      actualLeftField b X := by
  letI := operatorGLChartedSpace b
  funext g
  rw [ambientField_pullback b, actualLeftField_apply]
  rfl

theorem actualLeftField_smooth (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    letI : IsManifold IA ∞ U := operatorGL_isManifold b
    ContMDiff IA (IA).tangent ∞ (fun g : U => (⟨g, actualLeftField b X g⟩ : TangentBundle IA U)) := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  rw [← actualLeftField_pullback b X]
  have hi (g : U) : (mfderiv IA IA ((↑) : U → A) g).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ A, (actualOperatorGL_val_mfderiv b g).symm⟩
  exact (ambientLeftField_smooth X).mpullback_vectorField
    (nativeOperatorGL_smooth_val b) hi (by simp)

omit [FiniteDimensional ℝ V] in
private theorem ambientLeftField_bracket (X Y a : A) :
    VectorField.mlieBracket IA (ambientLeftField X) (ambientLeftField Y) a =
      a * (X * Y - Y * X) := by
  rw [← VectorField.mlieBracketWithin_univ,
    VectorField.mlieBracketWithin_eq_lieBracketWithin, VectorField.lieBracketWithin_univ]
  let R (Z : A) : A →L[ℝ] A := (ContinuousLinearMap.mul ℝ A).flip Z
  change fderiv ℝ (R Y : A → A) a (a * X) - fderiv ℝ (R X : A → A) a (a * Y) =
    a * (X * Y - Y * X)
  rw [(R Y).fderiv, (R X).fderiv]
  change (a * X) * Y - (a * Y) * X = a * (X * Y - Y * X)
  rw [mul_sub, mul_assoc, mul_assoc]

/-- The genuine manifold bracket at each operator unit is the original
left-translated field of the commutator, with sign XY − YX. -/
theorem actualLeftField_mlieBracket (b : Basis ι ℝ V) (X Y : A) (g : U) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (actualLeftField b X) (actualLeftField b Y) g =
      actualLeftField b (actualOperatorBracket X Y) g := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  letI : IsManifold IA (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let j : U → A := fun u => u.val
  have hj : ContMDiffAt IA IA ∞ j g := (nativeOperatorGL_smooth_val b).contMDiffAt
  have hh := VectorField.mpullback_mlieBracket (I := IA) (I' := IA)
    (V := ambientLeftField X) (W := ambientLeftField Y) (f := j) (x₀ := g)
    ((ambientLeftField_smooth X).contMDiffAt.mdifferentiableAt (by simp))
    ((ambientLeftField_smooth Y).contMDiffAt.mdifferentiableAt (by simp))
    hj (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact ENat.LEInfty.out)
  change VectorField.mpullback IA IA (fun u : U => u.val)
      (VectorField.mlieBracket IA (ambientLeftField X) (ambientLeftField Y)) g =
    VectorField.mlieBracket IA
      (VectorField.mpullback IA IA (fun u : U => u.val) (ambientLeftField X))
      (VectorField.mpullback IA IA (fun u : U => u.val) (ambientLeftField Y)) g at hh
  rw [ambientField_pullback b, actualLeftField_pullback b X,
    actualLeftField_pullback b Y, ambientLeftField_bracket] at hh
  rw [← hh, actualLeftField_apply, actualOperatorBracket_apply]

/-- Evaluating the honest vector-field bracket at the unit gives the
commutator, not its negative; compare the actual Ad-exp derivative. -/
theorem actualLeftField_mlieBracket_one (b : Basis ι ℝ V) (X Y : A) :
    letI := operatorGLChartedSpace b
    VectorField.mlieBracket IA (actualLeftField b X) (actualLeftField b Y) (1 : U) =
      X * Y - Y * X := by
  letI := operatorGLChartedSpace b
  rw [actualLeftField_mlieBracket b, actualLeftField_at_one, actualOperatorBracket_apply]

theorem actualLeftField_mlieBracket_is_exp_ad_derivative (b : Basis ι ℝ V) (X Y : A) :
    letI := operatorGLChartedSpace b
    HasDerivAt (fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t) Y)
      (VectorField.mlieBracket IA (actualLeftField b X) (actualLeftField b Y) (1 : U)) 0 := by
  letI := operatorGLChartedSpace b
  rw [actualLeftField_mlieBracket_one b]
  exact nativeOperatorAdjoint_exp_printed_commutator b X Y

#print axioms actualLeftTranslation_mfderiv
#print axioms actualLeftField_at_one
#print axioms actualLeftField_leftInvariant
#print axioms actualLeftField_smooth
#print axioms actualLeftField_mlieBracket
#print axioms actualLeftField_mlieBracket_one
#print axioms actualLeftField_mlieBracket_is_exp_ad_derivative
end CannasHarness.Chapter21ActualRealOperatorGLLeftBracket

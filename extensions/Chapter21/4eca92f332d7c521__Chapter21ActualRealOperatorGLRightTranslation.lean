import CannasHarness.Chapter21ActualRealOperatorGLAdjoint

/-!
Cannas §21.3 Definition 21.4, original PDF p136 b007, and §21.5's
right analogue of translation invariance (p138 b006). Actual right
multiplication on the original real operator GL(V) is a smooth
right action, so its diffeomorphisms compose in reversed order.
The native derivative is actual right multiplication in the same
operator-norm chart. No new Lie-group atlas is installed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Function Module
open scoped Manifold ContDiff

namespace CannasHarness.Chapter21ActualRealOperatorGLRightTranslation

open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup
  Chapter21ActualRealOperatorGLAdjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "UG" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)

private local instance operatorEndComplete : CompleteSpace A :=
  FiniteDimensional.complete ℝ A

/-- The actual right evaluation in the original stock product group. -/
theorem operatorRightEvaluation_smooth (b : Basis ι ℝ V) :
    letI := operatorGLChartedSpace b
    ContMDiff ((IA).prod IA) IA ∞ (fun p : UG × UG => p.1 * p.2) :=
  nativeOperatorGL_smooth_mul b

theorem actualRightTranslation_smooth (b : Basis ι ℝ V) (g : UG) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IA ∞ (fun h : UG => h * g) := by
  letI := operatorGLChartedSpace b
  exact (operatorRightEvaluation_smooth b).comp (contMDiff_id.prodMk contMDiff_const)

/-- The genuine native diffeomorphism, not a replacement equivariant
set. Its inverse is the very same right translation by g⁻¹. -/
def actualRightTranslation (b : Basis ι ℝ V) (g : UG) :
    letI := operatorGLChartedSpace b
    UG ≃ₘ⟮IA,IA⟯ UG :=
  letI := operatorGLChartedSpace b
  { toEquiv := Equiv.mulRight g
    contMDiff_toFun := actualRightTranslation_smooth b g
    contMDiff_invFun := actualRightTranslation_smooth b g⁻¹ }

theorem actualRightTranslation_symm (b : Basis ι ℝ V) (g : UG) :
    letI := operatorGLChartedSpace b
    (actualRightTranslation b g).symm = actualRightTranslation b g⁻¹ := by
  letI := operatorGLChartedSpace b
  apply Diffeomorph.ext
  intro x
  rfl

/-- This precise order is the anti-homomorphism convention: R_g∘R_h=R_{hg}. -/
theorem actualRightTranslation_comp (b : Basis ι ℝ V) (g h : UG) :
    letI := operatorGLChartedSpace b
    (actualRightTranslation b h).trans (actualRightTranslation b g) =
      actualRightTranslation b (h * g) := by
  letI := operatorGLChartedSpace b
  apply Diffeomorph.ext
  intro x
  change (x * h) * g = x * (h * g)
  exact mul_assoc _ _ _

/-- The same right translations bundled as a homomorphism from
the opposite group into actual permutations. -/
def actualRightAntiRepresentation : UGᵐᵒᵖ →* Equiv.Perm UG where
  toFun g := Equiv.mulRight (MulOpposite.unop g)
  map_one' := by
    apply Equiv.ext
    intro x
    change x * 1 = x
    exact mul_one x
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change x * (MulOpposite.unop h * MulOpposite.unop g) =
      (x * MulOpposite.unop h) * MulOpposite.unop g
    exact (mul_assoc _ _ _).symm

theorem actualRightAntiRepresentation_native (b : Basis ι ℝ V) (g : UG) :
    letI := operatorGLChartedSpace b
    actualRightAntiRepresentation (MulOpposite.op g) =
      (actualRightTranslation b g).toEquiv :=
  rfl

/-- Native dR_g is actual right multiplication by the underlying
operator g. No coordinate identification other than the previously
verified literal norm chart and d(val)=id is assumed. -/
theorem actualRightTranslation_mfderiv (b : Basis ι ℝ V) (g h : UG) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (fun a : UG => a * g) h = (ContinuousLinearMap.mul ℝ A).flip g.val := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ UG := operatorGL_isManifold b
  let j : UG → A := fun a => a.val
  let f : UG → UG := fun a => a * g
  let R := (ContinuousLinearMap.mul ℝ A).flip g.val
  have hj (a : UG) : MDifferentiableAt IA IA j a :=
    (nativeOperatorGL_smooth_val b).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IA IA f h :=
    (actualRightTranslation_smooth b g).contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp (f := f) (g := j) h (hj (f h)) hf
  have hR : ContMDiff IA IA ∞ (R : A → A) := R.contMDiff
  have h₂ := mfderiv_comp (f := j) (g := (R : A → A)) h
    (hR.contMDiffAt.mdifferentiableAt (by simp)) (hj h)
  have he : j ∘ f = (R : A → A) ∘ j := rfl
  rw [he] at h₁
  have hh := h₁.symm.trans h₂
  change (mfderiv IA IA ((↑) : UG → A) (f h)).comp (mfderiv IA IA f h) =
    (mfderiv IA IA (R : A → A) (j h)).comp (mfderiv IA IA ((↑) : UG → A) h) at hh
  rw [actualOperatorGL_val_mfderiv b (f h), actualOperatorGL_val_mfderiv b h, R.mfderiv_eq] at hh
  change (ContinuousLinearMap.id ℝ A).comp (mfderiv IA IA f h : A →L[ℝ] A) =
    R.comp (ContinuousLinearMap.id ℝ A) at hh
  simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using hh

/-- The genuine native right field obtained by differentiating at 1. -/
def actualRightField (b : Basis ι ℝ V) (X : A) (g : UG) :
    letI := operatorGLChartedSpace b
    TangentSpace IA g :=
  letI := operatorGLChartedSpace b
  mfderiv IA IA (fun h : UG => h * g) (1 : UG) X

theorem actualRightField_apply (b : Basis ι ℝ V) (X : A) (g : UG) :
    actualRightField b X g = X * g.val := by
  unfold actualRightField
  rw [actualRightTranslation_mfderiv b g 1]
  rfl

theorem actualRightField_at_one (b : Basis ι ℝ V) (X : A) :
    actualRightField b X (1 : UG) = X := by
  rw [actualRightField_apply]
  exact mul_one X

theorem actualRightField_rightInvariant (b : Basis ι ℝ V) (X : A) (g h : UG) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (fun a : UG => a * h) g (actualRightField b X g) =
      actualRightField b X (g * h) := by
  letI := operatorGLChartedSpace b
  rw [actualRightTranslation_mfderiv b h g, actualRightField_apply, actualRightField_apply]
  change (X * g.val) * h.val = X * (g.val * h.val)
  exact mul_assoc _ _ _

#print axioms actualRightTranslation
#print axioms actualRightTranslation_symm
#print axioms actualRightTranslation_comp
#print axioms actualRightAntiRepresentation
#print axioms actualRightAntiRepresentation_native
#print axioms actualRightTranslation_mfderiv
#print axioms actualRightField_at_one
#print axioms actualRightField_rightInvariant
end CannasHarness.Chapter21ActualRealOperatorGLRightTranslation

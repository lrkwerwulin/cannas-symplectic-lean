import CannasHarness.Chapter21ActualRealOperatorGLLieGroup
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
Cannas da Silva §21.5 PDF p138 b009–p139 b001: differentiate actual
conjugation at the identity. Here the group is the original continuous
operator units on a finite-dimensional real V, with the exact native
operator-norm atlas and unchanged stock multiplication. The tangent
identification is certified against its literal forgetful chart.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set Topology Module
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
namespace CannasHarness.Chapter21ActualRealOperatorGLAdjoint

open Chapter21ActualRealMatrixAdjoint Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "M" => Matrix ι ι ℝ
local notation "IA" => 𝓘(ℝ,A)

/-- Actual preferred chart, as a function on the actual units. -/
theorem actualOperatorGL_extChartAt (b : Basis ι ℝ V) (u : U) :
    letI := operatorGLChartedSpace b
    ((extChartAt IA u) : U → A) = ((↑) : U → A) := by
  letI := operatorGLChartedSpace b
  rw [extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
  funext v
  exact operatorGL_chart_value b u v

theorem actualOperatorGL_val_mfderiv (b : Basis ι ℝ V) (u : U) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA ((↑) : U → A) u = ContinuousLinearMap.id ℝ A := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  rw [← actualOperatorGL_extChartAt b u]
  exact mfderiv_extChartAt_self

/-- The genuine operator tangent, in the native open embedding chart.
We state the model identification with its actual chart derivative. -/
def actualOperatorGL_tangentVal (b : Basis ι ℝ V) (u : U) :
    letI := operatorGLChartedSpace b
    TangentSpace IA u ≃L[ℝ] A :=
  ContinuousLinearEquiv.refl ℝ A

theorem actualOperatorGL_tangentVal_is_mfderiv (b : Basis ι ℝ V) (u : U) :
    letI := operatorGLChartedSpace b
    (actualOperatorGL_tangentVal b u).toContinuousLinearMap =
      mfderiv IA IA ((↑) : U → A) u := by
  letI := operatorGLChartedSpace b
  rw [actualOperatorGL_val_mfderiv b u]
  rfl

def nativeOperatorConjugation (g h : U) : U :=
  g*h*g⁻¹

theorem nativeOperatorConjugation_smooth (b : Basis ι ℝ V) (g : U) :
    letI := operatorGLChartedSpace b
    ContMDiff IA IA ∞ (nativeOperatorConjugation g) := by
  letI := operatorGLChartedSpace b
  have hg : ContMDiff IA IA ∞ (fun h : U => g*h) :=
    (nativeOperatorGL_smooth_mul b).comp (contMDiff_const.prodMk contMDiff_id)
  exact (nativeOperatorGL_smooth_mul b).comp (hg.prodMk contMDiff_const)

/-- Literal composition by g on the left and by g⁻¹ on the right
in the continuous endomorphism algebra of the original V. -/
def ambientOperatorConj (g : U) : A →L[ℝ] A :=
  ((ContinuousLinearMap.mul ℝ A).flip (g⁻¹ : U).val).comp
    (ContinuousLinearMap.mul ℝ A g.val)

omit [FiniteDimensional ℝ V] in
theorem ambientOperatorConj_apply (g : U) (X : A) :
    ambientOperatorConj g X = g.val * X * (g⁻¹ : U).val :=
  rfl

theorem nativeOperatorConjugation_mfderiv (b : Basis ι ℝ V) (g h : U) :
    letI := operatorGLChartedSpace b
    mfderiv IA IA (nativeOperatorConjugation g) h = ambientOperatorConj g := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  let j : U → A := fun u => u.val
  let f := nativeOperatorConjugation g
  let L := ambientOperatorConj g
  have hj (u : U) : MDifferentiableAt IA IA j u :=
    (nativeOperatorGL_smooth_val b).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IA IA f h :=
    (nativeOperatorConjugation_smooth b g).contMDiffAt.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp (f := f) (g := j) h (hj (f h)) hf
  have hL : ContMDiff IA IA ∞ (L : A → A) := L.contMDiff
  have h₂ := mfderiv_comp (f := j) (g := (L : A → A)) h
    (hL.contMDiffAt.mdifferentiableAt (by simp)) (hj h)
  have he : j ∘ f = (L : A → A) ∘ j := rfl
  rw [he] at h₁
  have hh := h₁.symm.trans h₂
  change (mfderiv IA IA ((↑) : U → A) (f h)).comp (mfderiv IA IA f h) =
    (mfderiv IA IA (L : A → A) (j h)).comp (mfderiv IA IA ((↑) : U → A) h) at hh
  rw [actualOperatorGL_val_mfderiv b (f h),actualOperatorGL_val_mfderiv b h,L.mfderiv_eq] at hh
  change (ContinuousLinearMap.id ℝ A).comp (mfderiv IA IA f h : A →L[ℝ] A) =
    L.comp (ContinuousLinearMap.id ℝ A) at hh
  simpa only [ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id] using hh

/-- The native adjoint is defined by the actual manifold derivative
at the unit of the original operator group. -/
def actualNativeOperatorAdjoint (b : Basis ι ℝ V) (g : U) : A →L[ℝ] A :=
  letI := operatorGLChartedSpace b
  mfderiv IA IA (nativeOperatorConjugation g) (1 : U)

theorem actualNativeOperatorAdjoint_apply (b : Basis ι ℝ V) (g : U) (X : A) :
    actualNativeOperatorAdjoint b g X = g.val * X * (g⁻¹ : U).val := by
  unfold actualNativeOperatorAdjoint
  rw [nativeOperatorConjugation_mfderiv b g 1]
  rfl

private theorem actualNativeOperatorAdjoint_inverse (b : Basis ι ℝ V) (g : U) (X : A) :
    actualNativeOperatorAdjoint b g⁻¹ (actualNativeOperatorAdjoint b g X) = X := by
  rw [actualNativeOperatorAdjoint_apply,actualNativeOperatorAdjoint_apply,inv_inv]
  calc
    (g⁻¹ : U).val * (g.val * X * (g⁻¹ : U).val) * g.val =
        ((g⁻¹ : U).val * g.val) * X * ((g⁻¹ : U).val * g.val) := by
      simp only [mul_assoc]
    _ = X := by rw [Units.inv_mul,one_mul,mul_one]

/-- Invertibility holds in the actual operator norm model, with the
inverse furnished by differentiating conjugation by the inverse unit. -/
def actualNativeOperatorAdjointEquiv (b : Basis ι ℝ V) (g : U) : A ≃L[ℝ] A :=
  ContinuousLinearEquiv.equivOfInverse
    (actualNativeOperatorAdjoint b g) (actualNativeOperatorAdjoint b g⁻¹)
    (actualNativeOperatorAdjoint_inverse b g) (by
      intro X
      simpa only [inv_inv] using actualNativeOperatorAdjoint_inverse b g⁻¹ X)

theorem actualNativeOperatorAdjoint_matrix (b : Basis ι ℝ V) (g : U) (X : A) :
    operatorMatrixAlg b (actualNativeOperatorAdjoint b g X) =
      (operatorMatrixUnits b g).val * operatorMatrixAlg b X * ((operatorMatrixUnits b g)⁻¹).val := by
  rw [actualNativeOperatorAdjoint_apply,map_mul,map_mul,← map_inv]
  rfl

#print axioms actualOperatorGL_extChartAt
#print axioms actualOperatorGL_val_mfderiv
#print axioms actualOperatorGL_tangentVal_is_mfderiv
#print axioms nativeOperatorConjugation_smooth
#print axioms nativeOperatorConjugation_mfderiv
#print axioms actualNativeOperatorAdjoint_apply
#print axioms actualNativeOperatorAdjointEquiv
#print axioms actualNativeOperatorAdjoint_matrix
end CannasHarness.Chapter21ActualRealOperatorGLAdjoint

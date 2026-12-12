import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-! The actual matrix exponentials form a unitary curve. Differentiating its
conjugation action in the ambient matrix space gives the literal bracket. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix Matrix.Norms.Operator
open NormedSpace
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem hw16MatrixContinuousStar : ContinuousStar M where
  continuous_star := by
    change Continuous (fun A : M => Aᴴ)
    exact Continuous.matrix_conjTranspose (A := fun A : M => A) continuous_id

attribute [local instance] hw16MatrixContinuousStar

theorem hw16Exponential_is_unitary (X : M) (hX : Xᴴ = -X) (t : ℝ) :
    exp (t • X) ∈ U := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,
    star_trivial,hX,smul_neg]

def hw16UnitaryExpCurve (X : M) (hX : Xᴴ = -X) (t : ℝ) : U :=
  ⟨exp (t • X),hw16Exponential_is_unitary X hX t⟩

theorem hw16UnitaryExpCurve_zero (X : M) (hX : Xᴴ = -X) :
    hw16UnitaryExpCurve X hX 0 = 1 := by
  apply Subtype.ext
  change exp ((0:ℝ) • X) = 1
  rw [zero_smul,exp_zero]

theorem hw16UnitaryExpCurve_add (X : M) (hX : Xᴴ = -X) (s t : ℝ) :
    hw16UnitaryExpCurve X hX (s+t) = hw16UnitaryExpCurve X hX s * hw16UnitaryExpCurve X hX t := by
  apply Subtype.ext
  change exp ((s+t) • X) = exp (s • X) * exp (t • X)
  have h : Commute (s • X) (t • X) := ((Commute.refl X).smul_right t).smul_left s
  rw [add_smul,exp_add_of_commute h]

theorem hw16UnitaryExpCurve_hasDerivAt_zero (X : M) (hX : Xᴴ = -X) :
    HasDerivAt (fun t : ℝ => (hw16UnitaryExpCurve X hX t : M)) X 0 := by
  change HasDerivAt (fun t : ℝ => exp (t • X)) X 0
  simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0

theorem hw16Unitary_conjTranspose_eq_inverse (A : U) :
    (A : M)⁻¹ = (A : M)ᴴ := by
  apply Matrix.inv_eq_right_inv
  exact (Unitary.mem_iff.mp A.property).2

theorem hw16UnitaryExpCurve_adjoint (X : M) (hX : Xᴴ = -X) (t : ℝ) :
    ((hw16UnitaryExpCurve X hX t : U) : M)ᴴ = exp (t • (-X)) := by
  change (exp (t • X))ᴴ = exp (t • (-X))
  rw [← Matrix.star_eq_conjTranspose,star_exp,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_smul,star_trivial,hX]

def hw16UnitaryConjugate (A : U) (ξ : M) : M :=
  (A : M) * ξ * (A : M)ᴴ

theorem hw16UnitaryConjugate_eq_inverse (A : U) (ξ : M) :
    hw16UnitaryConjugate A ξ = (A : M) * ξ * (A : M)⁻¹ := by
  rw [hw16UnitaryConjugate,hw16Unitary_conjTranspose_eq_inverse]

theorem hw16UnitaryConjugate_hermitian (A : U) {ξ : M} (hξ : ξᴴ = ξ) :
    (hw16UnitaryConjugate A ξ)ᴴ = hw16UnitaryConjugate A ξ := by
  rw [hw16UnitaryConjugate,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,hξ,Matrix.mul_assoc]

def hw16ExponentialConjugation (X : M) (hX : Xᴴ = -X) (ξ : M) (t : ℝ) : M :=
  hw16UnitaryConjugate (hw16UnitaryExpCurve X hX t) ξ

theorem hw16ExponentialConjugation_formula (X : M) (hX : Xᴴ = -X) (ξ : M) (t : ℝ) :
    hw16ExponentialConjugation X hX ξ t = exp (t • X) * ξ * exp (t • (-X)) := by
  rw [hw16ExponentialConjugation,hw16UnitaryConjugate,hw16UnitaryExpCurve_adjoint]
  rfl

theorem hw16ExponentialConjugation_zero (X : M) (hX : Xᴴ = -X) (ξ : M) :
    hw16ExponentialConjugation X hX ξ 0 = ξ := by
  rw [hw16ExponentialConjugation_formula]
  simp only [zero_smul,exp_zero,one_mul,mul_one]

/-- Differentiate the actual conjugation path at every real time, not
only a prescribed path jet at the identity. -/
theorem hw16ExponentialConjugation_hasDerivAt (X : M) (hX : Xᴴ = -X) (ξ : M) (t : ℝ) :
    HasDerivAt (hw16ExponentialConjugation X hX ξ)
      (X * hw16ExponentialConjugation X hX ξ t - hw16ExponentialConjugation X hX ξ t * X) t := by
  have h : hw16ExponentialConjugation X hX ξ =
      fun s : ℝ => exp (s • X) * ξ * exp (s • (-X)) :=
    funext (hw16ExponentialConjugation_formula X hX ξ)
  rw [h]
  have hA := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  have hB := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t
  have H := (hA.mul_const ξ).mul hB
  change HasDerivAt (fun s : ℝ => exp (s • X) * ξ * exp (s • (-X))) _ t at H
  simpa only [mul_neg,Matrix.mul_assoc,sub_eq_add_neg] using H

theorem homework16_5_actual_matrix_conjugation_generator (X : M) (hX : Xᴴ = -X) (ξ : M) :
    HasDerivAt (hw16ExponentialConjugation X hX ξ) (X*ξ-ξ*X) 0 := by
  simpa only [hw16ExponentialConjugation_zero] using hw16ExponentialConjugation_hasDerivAt X hX ξ 0

#print axioms hw16Exponential_is_unitary
#print axioms hw16UnitaryExpCurve_add
#print axioms hw16UnitaryExpCurve_hasDerivAt_zero
#print axioms hw16UnitaryConjugate_eq_inverse
#print axioms hw16ExponentialConjugation_hasDerivAt
#print axioms homework16_5_actual_matrix_conjugation_generator
end CannasHarness.Smooth.Ch21HW16

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Constructions

/-!
Cannas da Silva §21.5, physical PDF139 printed p.131 b002.
For the actual real general linear matrix group, the ambient matrix
chart is open, and the actual matrix-exponential subgroup generates
the printed adjoint commutator. No integration assertion for an
arbitrary matrix Lie subgroup is used.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter Topology NormedSpace
open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace CannasHarness.Chapter21ActualRealMatrixAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ

/-- The true matrix values of the actual general linear group. -/
theorem gl_matrix_range : Set.range ((↑) : G → M) = {A : M | A.det ≠ 0} := by
  ext A
  change IsUnit A ↔ A.det ≠ 0
  exact (Matrix.isUnit_iff_isUnit_det A).trans isUnit_iff_ne_zero

theorem gl_matrix_range_open : IsOpen (Set.range ((↑) : G → M)) := by
  rw [gl_matrix_range]
  have hc : Continuous (Matrix.det : M → ℝ) := continuous_id.matrix_det
  exact ((isClosed_singleton : IsClosed ({0} : Set ℝ)).isOpen_compl).preimage hc

/-- The chart is the actual matrix inclusion, with the original units
topology; continuity of the real determinant inverse verifies the
embedding, rather than stipulating a subspace topology. -/
theorem gl_matrix_open_embedding : IsOpenEmbedding ((↑) : G → M) := by
  have hc : ContinuousOn (Inv.inv : M → M) {A : M | IsUnit A} := by
    intro A hA
    have hd : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    have hInv : ContinuousAt (Ring.inverse : ℝ → ℝ) A.det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hd
    exact (continuousAt_matrix_inv A hInv).continuousWithinAt
  exact ⟨Units.isEmbedding_val_mk' hc (fun g => (Matrix.coe_units_inv g).symm),
    gl_matrix_range_open⟩

/-- The actual GL curve with the literal real matrix exponential and
its actual inverse. -/
def glExp (X : M) (t : ℝ) : G where
  val := exp (t • X)
  inv := exp (t • (-X))
  val_inv := by
    rw [smul_neg,← exp_add_of_commute ((Commute.refl (t • X)).neg_right),add_neg_cancel,exp_zero]
  inv_val := by
    rw [smul_neg,← exp_add_of_commute ((Commute.refl (t • X)).neg_left),neg_add_cancel,exp_zero]

theorem glExp_zero (X : M) : glExp X 0 = 1 := by
  apply Units.ext
  change exp ((0:ℝ) • X) = 1
  rw [zero_smul,exp_zero]

theorem glExp_add (X : M) (s t : ℝ) : glExp X (s+t) = glExp X s * glExp X t := by
  apply Units.ext
  change exp ((s+t) • X) = exp (s • X) * exp (t • X)
  rw [add_smul,exp_add_of_commute (((Commute.refl X).smul_right t).smul_left s)]

theorem glExp_actual_tangent (X : M) :
    HasDerivAt (fun t : ℝ => (glExp X t : M)) X 0 := by
  change HasDerivAt (fun t : ℝ => exp (t • X)) X 0
  simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0

/-- Matrix expression for the actual adjoint and its extension to the
ambient matrix chart. -/
def glConjugate (g : G) (Y : M) : M :=
  (g : M) * Y * (↑(g⁻¹) : M)

theorem glConjugate_actual_matrix_chart (g u : G) :
    glConjugate g (u : M) = ((g * u * g⁻¹ : G) : M) :=
  rfl

def glAdjointLinear (g : G) : M →L[ℝ] M :=
  ((ContinuousLinearMap.mul ℝ M).flip (↑(g⁻¹) : M)).comp
    (ContinuousLinearMap.mul ℝ M (g : M))

theorem glAdjointLinear_apply (g : G) (Y : M) :
    glAdjointLinear g Y = (g : M) * Y * (↑(g⁻¹) : M) :=
  rfl

/-- This is the genuine derivative of group conjugation in the original
open GL chart, not an assumed matrix adjoint operator. -/
theorem glConjugation_fderivWithin_chart (g : G) :
    fderivWithin ℝ (glConjugate g) (Set.range ((↑) : G → M)) (1 : M) =
      glAdjointLinear g := by
  have h : HasFDerivAt (glConjugate g) (glAdjointLinear g) (1 : M) :=
    (glAdjointLinear g).hasFDerivAt
  have hone : (1 : M) ∈ Set.range ((↑) : G → M) := ⟨1,rfl⟩
  exact h.hasFDerivWithinAt.fderivWithin (gl_matrix_range_open.uniqueDiffWithinAt hone)

theorem glExp_adjoint_formula (X Y : M) (t : ℝ) :
    glAdjointLinear (glExp X t) Y = exp (t • X) * Y * exp (t • (-X)) :=
  rfl

theorem glExp_adjoint_at_zero (X Y : M) :
    glAdjointLinear (glExp X 0) Y = Y := by
  rw [glExp_adjoint_formula]
  simp only [zero_smul,exp_zero,one_mul,mul_one]

/-- Differentiate the literal real GL adjoint conjugation at any real
time, in the genuine ambient matrix coordinates. -/
theorem glExp_actual_adjoint_hasDerivAt (X Y : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => glAdjointLinear (glExp X s) Y)
      (X * glAdjointLinear (glExp X t) Y - glAdjointLinear (glExp X t) Y * X) t := by
  simp only [glExp_adjoint_formula]
  have hA := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  have hB := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t
  have hh := (hA.mul_const Y).mul hB
  change HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (s • (-X))) _ t at hh
  simpa only [mul_neg,Matrix.mul_assoc,sub_eq_add_neg] using hh

/-- The printed derivative of Ad(exp tX)Y at the identity is exactly
the original matrix bracket. -/
theorem original_ch21_matrix_group_adjoint_commutator (X Y : M) :
    HasDerivAt (fun s : ℝ => glAdjointLinear (glExp X s) Y) (X * Y - Y * X) 0 := by
  simpa only [glExp_adjoint_at_zero] using glExp_actual_adjoint_hasDerivAt X Y 0

/-- When the actual exponential path stays in a supplied matrix subgroup,
it is a genuine one-parameter subgroup there. This is not an assertion
about which ambient matrices are tangent to that subgroup. -/
def subgroupExp (S : Subgroup G) (X : M) (hX : ∀ t : ℝ, glExp X t ∈ S) (t : ℝ) : S :=
  ⟨glExp X t,hX t⟩

theorem subgroupExp_add (S : Subgroup G) (X : M) (hX : ∀ t : ℝ, glExp X t ∈ S) (s t : ℝ) :
    subgroupExp S X hX (s+t) = subgroupExp S X hX s * subgroupExp S X hX t := by
  apply Subtype.ext
  exact glExp_add X s t

theorem subgroupExp_actual_conjugation_derivative (S : Subgroup G) (X : M)
    (hX : ∀ t : ℝ, glExp X t ∈ S) (Y : M) :
    HasDerivAt (fun t : ℝ =>
      ((subgroupExp S X hX t : G) : M) * Y * (↑((subgroupExp S X hX t : G)⁻¹) : M))
      (X * Y - Y * X) 0 :=
  original_ch21_matrix_group_adjoint_commutator X Y

#print axioms gl_matrix_range
#print axioms gl_matrix_open_embedding
#print axioms glExp_add
#print axioms glExp_actual_tangent
#print axioms glConjugate_actual_matrix_chart
#print axioms glConjugation_fderivWithin_chart
#print axioms glExp_actual_adjoint_hasDerivAt
#print axioms original_ch21_matrix_group_adjoint_commutator
#print axioms subgroupExp_add
#print axioms subgroupExp_actual_conjugation_derivative

end CannasHarness.Chapter21ActualRealMatrixAdjoint

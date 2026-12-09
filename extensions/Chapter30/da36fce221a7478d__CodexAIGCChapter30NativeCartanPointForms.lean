import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! Cannas, Homework 23(2a), frozen physical p205:b002 / p206:b001.
The actual differential forms on the one-point manifold and their
degree-zero Cartan tensor with the complex polynomial algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

open scoped Manifold ContDiff TensorProduct Polynomial
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPoint

abbrev PointForm (k : ℕ) := Form PUnit PUnit k

theorem pointForm_isSmooth (k : ℕ) (α : PointForm k) : Form.IsSmooth α := by
  intro p
  have h : Form.inChart α p = Function.const PUnit (Form.inChart α p PUnit.unit) := by
    funext x
    cases x
    rfl
  rw [h]
  exact contDiffOn_const

/-- Actual forms on the point vanish in all positive degrees, because
every tangent vector (not merely every closed form) is zero. -/
theorem pointForm_succ_eq_zero (k : ℕ) (α : PointForm (k+1)) : α = 0 := by
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have h : v 0 = 0 := by
    change (show PUnit from v 0) = (0 : PUnit)
    exact Subsingleton.elim _ _
  exact (α p).map_coord_zero 0 h

def pointZeroFormOfValue (r : ℝ) : PointForm 0 :=
  fun p ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ,PUnit) p) (Fin 0) r

/-- Evaluation identifies the actual real 0-forms with their value
at the unique point. -/
def pointZeroFormEquiv : PointForm 0 ≃ₗ[ℝ] ℝ where
  toFun α := α PUnit.unit 0
  invFun := pointZeroFormOfValue
  left_inv α := by
    funext p
    cases p
    apply ContinuousAlternatingMap.ext
    intro v
    have h : v = 0 := Subsingleton.elim _ _
    rw [h]
    simp [pointZeroFormOfValue]
  right_inv r := by simp [pointZeroFormOfValue]
  map_add' α β := rfl
  map_smul' r α := rfl

/-- The actual circle action on the one-point carrier. -/
@[reducible] def pointCircleAction : MulAction Circle PUnit where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem pointCircle_forms_invariant (k : ℕ) (α : PointForm k) (g : Circle) :
    (letI := pointCircleAction;
      Form.pullback (E := PUnit) (fun p : PUnit ↦ g • p) α) = α := by
  change Form.pullback (E := PUnit) (id : PUnit → PUnit) α = α
  funext p
  unfold Form.pullback
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

theorem pointExteriorDerivative_zero (k : ℕ) (α : PointForm k) :
    Form.exteriorDerivative α = 0 :=
  pointForm_succ_eq_zero k _

theorem pointCircleGenerator_zero (p : PUnit) (X : TangentSpace 𝓘(ℝ,PUnit) p) :
    X = 0 := by
  change (show PUnit from X) = (0 : PUnit)
  exact Subsingleton.elim _ _

/-- Every parametrized circle orbit has zero velocity on the point,
including the defining unit-speed orbit used for the infinitesimal action. -/
theorem pointCircleOrbitCurve_velocity (c : ℝ → Circle) (p : PUnit) :
    (letI := pointCircleAction;
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,PUnit) (fun t ↦ c t • p) 0 (1:ℝ)) = 0 :=
  pointCircleGenerator_zero p _

/-- The actual insertion of the circle generator is zero: the
generator on the one-point manifold is its zero tangent vector. -/
theorem pointCircleContraction_eval (k : ℕ) (α : PointForm (k+1)) (p : PUnit)
    (X : TangentSpace 𝓘(ℝ,PUnit) p)
    (v : Fin k → TangentSpace 𝓘(ℝ,PUnit) p) :
    α p (Fin.cons X v) = 0 := by
  have h : (Fin.cons X v : Fin (k+1) → TangentSpace 𝓘(ℝ,PUnit) p) 0 = 0 := by
    rw [Fin.cons_zero]
    exact pointCircleGenerator_zero p X
  exact (α p).map_coord_zero 0 h

abbrev PointCartanTensor := PointForm 0 ⊗[ℝ] Polynomial ℂ

/-- The actual Cartan tensor's only surviving geometric degree,
not merely a formal assignment of dimensions. -/
def pointCartanTensorEquiv : PointCartanTensor ≃ₗ[ℝ] Polynomial ℂ :=
  (TensorProduct.congr pointZeroFormEquiv (LinearEquiv.refl ℝ (Polynomial ℂ))).trans
    (TensorProduct.lid ℝ (Polynomial ℂ))

theorem pointCartanTensorEquiv_tmul (α : PointForm 0) (p : Polynomial ℂ) :
    pointCartanTensorEquiv (α ⊗ₜ[ℝ] p) = (pointZeroFormEquiv α) • p := by
  change TensorProduct.lid ℝ (Polynomial ℂ)
      (TensorProduct.congr pointZeroFormEquiv (LinearEquiv.refl ℝ (Polynomial ℂ)) (α ⊗ₜ[ℝ] p)) = _
  rw [TensorProduct.congr_tmul,LinearEquiv.refl_apply,TensorProduct.lid_tmul]

end CannasHarness.Smooth.Ch30CartanPoint

import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! The actual finite-dimensional real Lie dual and the literal evaluation
identification with its continuous bidual. The norm is induced on the *given*
Lie vector space, so no unrelated addition or scalar action is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch22HW17

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

scoped instance hw17LieNormedAddCommGroup : NormedAddCommGroup L :=
  NormedAddCommGroup.induced L (Fin (Module.finrank ℝ L) → ℝ)
    (Module.finBasis ℝ L).equivFun (Module.finBasis ℝ L).equivFun.injective

open scoped CannasHarness.Smooth.Ch22HW17

scoped instance hw17LieNormedSpace : NormedSpace ℝ L :=
  NormedSpace.induced ℝ L (Fin (Module.finrank ℝ L) → ℝ) (Module.finBasis ℝ L).equivFun

abbrev Hw17LieDual := StrongDual ℝ L

/-- On the given finite-dimensional Lie algebra every algebraic functional is
continuous, and the map is the identity on its values. -/
def hw17AlgebraicToContinuousDual : Module.Dual ℝ L ≃ₗ[ℝ] Hw17LieDual L :=
  LinearMap.toContinuousLinearMap

@[simp]
theorem hw17AlgebraicToContinuousDual_apply (φ : Module.Dual ℝ L) (X : L) :
    hw17AlgebraicToContinuousDual L φ X = φ X := rfl

/-- The canonical evaluation, as an actual continuous linear bidual
equivalence, for every finite-dimensional real Lie algebra. -/
def hw17ActualBidualEvaluation : L ≃L[ℝ] StrongDual ℝ (Hw17LieDual L) := by
  let D := hw17AlgebraicToContinuousDual L
  letI : FiniteDimensional ℝ (Hw17LieDual L) := D.finiteDimensional
  let D' : Module.Dual ℝ (Module.Dual ℝ L) ≃ₗ[ℝ] Module.Dual ℝ (Hw17LieDual L) :=
    D.arrowCongr (LinearEquiv.refl ℝ ℝ)
  let e : L ≃ₗ[ℝ] StrongDual ℝ (Hw17LieDual L) :=
    (Module.evalEquiv ℝ L).trans (D'.trans LinearMap.toContinuousLinearMap)
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := L)
    (F := StrongDual ℝ (Hw17LieDual L)) e

@[simp]
theorem hw17ActualBidualEvaluation_apply (X : L) (ξ : Hw17LieDual L) :
    hw17ActualBidualEvaluation L X ξ = ξ X := rfl

@[simp]
theorem hw17ActualBidualEvaluation_symm_apply (F : StrongDual ℝ (Hw17LieDual L)) (ξ : Hw17LieDual L) :
    ξ ((hw17ActualBidualEvaluation L).symm F) = F ξ := by
  rw [← hw17ActualBidualEvaluation_apply,ContinuousLinearEquiv.apply_symm_apply]

/-- The given Lie bracket as a bounded real bilinear map; finite dimension
supplies continuity, not a new hypothesis on the bracket. -/
def hw17ActualLieContinuousBracket : L →L[ℝ] L →L[ℝ] L :=
  let B := LinearMap.mk₂ ℝ (fun X Y : L => ⁅X,Y⁆)
    (fun _ _ _ => add_lie _ _ _) (fun _ _ _ => smul_lie _ _ _)
    (fun _ _ _ => lie_add _ _ _) (fun _ _ _ => lie_smul _ _ _)
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (L →ₗ[ℝ] L) ≃ₗ[ℝ] L →L[ℝ] L).toLinearMap.comp B)

@[simp]
theorem hw17ActualLieContinuousBracket_apply (X Y : L) :
    hw17ActualLieContinuousBracket L X Y = ⁅X,Y⁆ := rfl

/-- The infinitesimal coadjoint direction in the actual Lie dual, with
the Cannas sign convention ⟨ad⁎_X ξ,Y⟩ = ⟨ξ,[Y,X]⟩. No Lie-group action
or differentiation of a group is asserted by this algebraic construction. -/
def hw17CoadjointDirection (ξ : Hw17LieDual L) (X : L) : Hw17LieDual L :=
  ξ.comp ((hw17ActualLieContinuousBracket L).flip X)

@[simp]
theorem hw17CoadjointDirection_apply (ξ : Hw17LieDual L) (X Y : L) :
    hw17CoadjointDirection L ξ X Y = ξ ⁅Y,X⁆ := rfl

#print axioms hw17ActualBidualEvaluation
#print axioms hw17ActualBidualEvaluation_apply
#print axioms hw17ActualBidualEvaluation_symm_apply
#print axioms hw17ActualLieContinuousBracket
#print axioms hw17CoadjointDirection_apply
end CannasHarness.Smooth.Ch22HW17

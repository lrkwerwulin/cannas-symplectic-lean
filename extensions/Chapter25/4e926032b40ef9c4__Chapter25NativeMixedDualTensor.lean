import CannasHarness.Chapter25NativeMixedSlotEquivalence
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The actual degree-two mixed range of a real finite-dimensional tangent
splitting is identified with the tensor product of the ordinary duals of
its two actual tangent subspaces. The proof uses a true finite basis and the
ordinary tensor universal property, without importing Contraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
noncomputable section
open TensorProduct
namespace CannasHarness.Smooth.Ch25NativeDirectSum
open scoped BigOperators TensorProduct
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "End" => E →L[ℝ] E
local notation "Vert" => nativeVertical
local notation "Horiz" => nativeHorizontal

abbrev nativeMixedDualTensor (P : End) :=
  Module.Dual ℝ (Vert P) ⊗[ℝ] Module.Dual ℝ (Horiz P)

private def algebraicMixedEval (P : End) : nativeMixedDualTensor P →ₗ[ℝ]
    Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P) :=
  TensorProduct.lift (LinearMap.smulRightₗ :
    Module.Dual ℝ (Vert P) →ₗ[ℝ] Module.Dual ℝ (Horiz P) →ₗ[ℝ]
      Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P))

private theorem algebraicMixedEval_tmul (P : End) (f : Module.Dual ℝ (Vert P))
    (g : Module.Dual ℝ (Horiz P)) (v : Vert P) :
    algebraicMixedEval P (f ⊗ₜ[ℝ] g) v = f v • g := rfl

private def algebraicMixedCoeval {ι : Type*} [Fintype ι] (P : End)
    (b : Module.Basis ι ℝ (Vert P)) :
    (Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P)) →ₗ[ℝ] nativeMixedDualTensor P :=
  ∑ i, TensorProduct.mk ℝ _ _ (b.coord i) ∘ₗ
    LinearMap.applyₗ (R:=ℝ) (b i)

private theorem algebraicMixedCoeval_eval {ι : Type*} [Fintype ι] (P : End)
    (b : Module.Basis ι ℝ (Vert P)) (a : Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P)) :
    algebraicMixedCoeval P b a = ∑ i, b.coord i ⊗ₜ[ℝ] a (b i) := by
  simp only [algebraicMixedCoeval,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.applyₗ_apply_apply,TensorProduct.mk_apply]

private theorem algebraicMixedEval_coeval {ι : Type*} [Fintype ι] (P : End)
    (b : Module.Basis ι ℝ (Vert P)) (a : Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P)) :
    algebraicMixedEval P (algebraicMixedCoeval P b a) = a := by
  apply LinearMap.ext
  intro x
  rw [algebraicMixedCoeval_eval,map_sum,LinearMap.sum_apply]
  simp only [algebraicMixedEval_tmul,Module.Basis.coord_apply,← a.map_smul,← _root_.map_sum a]
  rw [b.sum_repr]

private theorem algebraicMixedCoeval_eval_inv {ι : Type*} [Fintype ι] (P : End)
    (b : Module.Basis ι ℝ (Vert P)) (t : nativeMixedDualTensor P) :
    algebraicMixedCoeval P b (algebraicMixedEval P t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | tmul f g =>
    calc
      _ = ∑ i, ((f (b i)) • b.coord i) ⊗ₜ[ℝ] g := by
        rw [algebraicMixedCoeval_eval]
        apply Finset.sum_congr rfl
        intro i _
        rw [algebraicMixedEval_tmul,TensorProduct.tmul_smul,TensorProduct.smul_tmul']
      _ = (∑ i, f (b i) • b.coord i) ⊗ₜ[ℝ] g := by rw [TensorProduct.sum_tmul]
      _ = f ⊗ₜ[ℝ] g := by rw [b.sum_dual_apply_smul_coord]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

variable [FiniteDimensional ℝ E]

private def algebraicMixedDualIso (P : End) : nativeMixedDualTensor P ≃ₗ[ℝ]
    Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P) :=
  let b := Module.finBasis ℝ (Vert P)
  LinearEquiv.ofLinear (algebraicMixedEval P) (algebraicMixedCoeval P b)
    (LinearMap.ext (algebraicMixedEval_coeval P b))
    (LinearMap.ext (algebraicMixedCoeval_eval_inv P b))

private def mixedToContinuous (P : End) :
    (Vert P →ₗ[ℝ] Module.Dual ℝ (Horiz P)) ≃ₗ[ℝ] (Vert P →L[ℝ] Horiz P →L[ℝ] ℝ) :=
  let e : Module.Dual ℝ (Horiz P) ≃ₗ[ℝ] Horiz P →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
  ((LinearEquiv.refl ℝ (Vert P)).arrowCongr e).trans LinearMap.toContinuousLinearMap

def nativeMixedDualTensorEquiv (P : End) (hp : P.comp P = P) :
    nativeMixedDualTensor P ≃ₗ[ℝ] LinearMap.range (mixedTwoProjection (W:=ℝ) P) :=
  ((algebraicMixedDualIso P).trans (mixedToContinuous P)).trans (nativeMixedSlotEquiv P hp).symm

theorem nativeMixedDualTensor_simple_eval (P : End) (hp : P.comp P = P)
    (f : Module.Dual ℝ (Vert P)) (g : Module.Dual ℝ (Horiz P)) (v : Fin 2 → E) :
    (nativeMixedDualTensorEquiv P hp (f ⊗ₜ[ℝ] g)).val v =
      f (nativeVertArg P (v 0)) * g (nativeHorizArg P (v 1)) -
      f (nativeVertArg P (v 1)) * g (nativeHorizArg P (v 0)) := by
  let b := mixedToContinuous P (algebraicMixedDualIso P (f ⊗ₜ[ℝ] g))
  change ((nativeMixedSlotEquiv P hp).symm b).val v = _
  rw [(nativeMixedSlotEquiv_literal P hp 0 b 0 0 v).2]
  change algebraicMixedEval P (f ⊗ₜ[ℝ] g) (nativeVertArg P (v 0)) (nativeHorizArg P (v 1)) -
    algebraicMixedEval P (f ⊗ₜ[ℝ] g) (nativeVertArg P (v 1)) (nativeHorizArg P (v 0)) = _
  simp only [algebraicMixedEval_tmul,LinearMap.smul_apply,smul_eq_mul]

#print axioms nativeMixedDualTensor_simple_eval
end CannasHarness.Smooth.Ch25NativeDirectSum

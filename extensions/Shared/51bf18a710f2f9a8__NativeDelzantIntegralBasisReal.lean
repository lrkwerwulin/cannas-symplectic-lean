import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Int.Units

/-! Actual real extension of the integer basis in the definition of a
Delzant vertex (Cannas da Silva, Definition 28.1, p.177). The extension
gives the literal real coordinate forms of primitive dual normals. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
noncomputable section
open scoped BigOperators Matrix
namespace NativeDelzantVertexCone

variable {n : ℕ}

private def realLinear (f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin' ((LinearMap.toMatrix' f).map (Int.castRingHom ℝ))

private theorem realLinear_id :
    realLinear (LinearMap.id : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) = LinearMap.id := by
  unfold realLinear
  rw [LinearMap.toMatrix'_id,Matrix.map_one _ (map_zero _) (map_one _),Matrix.toLin'_one]

private theorem realLinear_comp (f g : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) :
    realLinear (f.comp g) = (realLinear f).comp (realLinear g) := by
  unfold realLinear
  rw [LinearMap.toMatrix'_comp,Matrix.map_mul,Matrix.toLin'_mul]

private theorem realLinear_basisFun (f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) (i : Fin n) :
    realLinear f (Pi.basisFun ℝ (Fin n) i) =
      fun j ↦ (f (Pi.basisFun ℤ (Fin n) i) j : ℝ) := by
  funext j
  simp [realLinear,Pi.basisFun_apply,Matrix.mulVec_single,Matrix.col]

/-- Tensor extension of an integral automorphism, with the real-linear
inverse induced by the actual inverse integral matrix. -/
def realEquiv (f : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  { realLinear f.toLinearMap with
    invFun := realLinear f.symm.toLinearMap
    left_inv := fun x ↦ by
      change ((realLinear f.symm.toLinearMap).comp (realLinear f.toLinearMap)) x = x
      simp only [← realLinear_comp,LinearEquiv.symm_comp,realLinear_id,LinearMap.id_apply]
    right_inv := fun x ↦ by
      change ((realLinear f.toLinearMap).comp (realLinear f.symm.toLinearMap)) x = x
      simp only [← realLinear_comp,LinearEquiv.comp_symm,realLinear_id,LinearMap.id_apply] }

/-- The new basis vectors are the actual coordinate casts of the old ones. -/
def realBasis (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).map (realEquiv b.equivFun.symm)

theorem realBasis_apply (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    realBasis b i = fun j ↦ (b i j : ℝ) := by
  rw [realBasis,Module.Basis.map_apply]
  change realLinear b.equivFun.symm.toLinearMap (Pi.basisFun ℝ (Fin n) i) = _
  rw [realLinear_basisFun]
  have h : b.equivFun (b i) = Pi.basisFun ℤ (Fin n) i := by
    funext j
    simp [Module.Basis.equivFun_self,Pi.basisFun_apply,Pi.single_apply,eq_comm]
  simp only [LinearEquiv.coe_coe,← h,LinearEquiv.symm_apply_apply]

/-- The genuine dual integer row of the vertex basis. -/
def integralDualRow (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) :
    Fin n → ℤ :=
  fun j ↦ b.equivFun (Pi.basisFun ℤ (Fin n) j) i

/-- Specialization to the exact real coordinate functional of the
extended basis, not a merely abstract isomorphism. -/
theorem realBasis_repr_eq_dualRow (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (x : Fin n → ℝ) (i : Fin n) :
    (realBasis b).repr x i = ∑ j, (integralDualRow b i j : ℝ) * x j := by
  rw [← Module.Basis.equivFun_apply,realBasis,Module.Basis.map_equivFun,Pi.basisFun_equivFun]
  change realLinear b.equivFun.toLinearMap x i = _
  simp [realLinear,Matrix.mulVec, dotProduct, integralDualRow,Pi.basisFun_apply]

end NativeDelzantVertexCone

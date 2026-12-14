import CannasHarness.Chapter17ActualKahlerSplitHermitian
import CannasHarness.Chapter14ActualAlternatingTwoAB
import CannasHarness.Chapter14ActualCotangentPairing
import Mathlib.Tactic.Ring

/-! A coordinate-independent scalar extension of the original real
bilinear tensor. This does not replace the product chart model by a
coordinate isomorphism. On actual real lifts it is precisely the real
alternating tensor, with no residual normalization factor. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1280000
noncomputable section

open Module
open scoped TensorProduct
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Chapter14ActualComplexification

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
  [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

def cxKahlerScalarExtend (L : V →ₗ[ℝ] W) : Cx V →ₗ[ℂ] W :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (V →ₗ[ℝ] W) L)

theorem cx_kahler_scalar_extend_tmul (L : V →ₗ[ℝ] W) (a : ℂ) (v : V) :
    cxKahlerScalarExtend L (a ⊗ₜ[ℝ] v) = a • L v := rfl

end Algebra

section Bilinear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def cxKahlerRealPairExtension (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ActualMixedPairing (Cx V) (Cx V) :=
  cxKahlerScalarExtend (((cxCovectorAdjunction V).toLinearMap.restrictScalars ℝ).comp
    ((cxRealDualInclude V).comp B))

theorem cx_kahler_real_pair_extension_tmul (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (a b : ℂ) (u v : V) :
    cxKahlerRealPairExtension B (a ⊗ₜ[ℝ] u) (b ⊗ₜ[ℝ] v) =
      a * b * (B u v : ℂ) := by
  unfold cxKahlerRealPairExtension
  rw [cx_kahler_scalar_extend_tmul]
  change a * cxCovectorAdjunction V (cxRealDualInclude V (B u)) (b ⊗ₜ[ℝ] v) = _
  rw [cx_covector_adjunction_tmul, mul_assoc]
  rfl

def cxKahlerRealAltExtension (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ActualAltTwo (Cx V) :=
  let P := cxKahlerRealPairExtension B
  (1 / 2 : ℂ) • altTwoOfPair (P - mixedTranspose P) (fun u => sub_self (P u u))

theorem cx_kahler_real_alt_extension_on_real (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hB : ∀ u v, B u v = - B v u) (u v : V) :
    altTwoEval (cxKahlerRealAltExtension B) (realLift V u) (realLift V v) = (B u v : ℂ) := by
  change (1 / 2 : ℂ) * (cxKahlerRealPairExtension B (realLift V u) (realLift V v) -
    cxKahlerRealPairExtension B (realLift V v) (realLift V u)) = _
  simp only [cx_real_lift_apply,cx_kahler_real_pair_extension_tmul,one_mul]
  rw [hB v u,Complex.ofReal_neg]
  ring

end Bilinear

section Continuous
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cxKahlerRealPairingAsLinear (B : RealPairing V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun u := (B u).toLinearMap
  map_add' u v := by rw [map_add,ContinuousLinearMap.toLinearMap_add]
  map_smul' r u := by
    change (B (r • u)).toLinearMap = r • (B u).toLinearMap
    rw [map_smul,ContinuousLinearMap.toLinearMap_smul]

end Continuous

#print axioms cx_kahler_scalar_extend_tmul
#print axioms cx_kahler_real_pair_extension_tmul
#print axioms cx_kahler_real_alt_extension_on_real
#print axioms cxKahlerRealPairingAsLinear

end CannasHarness.Chapter17ActualKahlerGlobal

import CannasHarness.Chapter17ActualKahlerChartMatrix
import CannasHarness.Chapter14ActualAlternatingTwoWedgeSpan
import Mathlib.LinearAlgebra.Complex.Module

/-! The genuine coordinate derivatives and both signed covectors in the
same tensor-complexified continuous cotangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

noncomputable section
open Set Function
open scoped TensorProduct Manifold ContDiff Topology ComplexConjugate

namespace CannasHarness.Ch17ActualKahlerChart
open Ch17ActualKahlerProduct Chapter14ActualComplexification

/-- The actual real basis 1,i gives the needed finite-dimensional model
without loading the separate cardinality or geometric theory. -/
instance nativeKahlerCoordFiniteDimensional (n : ℕ) : FiniteDimensional ℝ (KahlerCoord n) := by
  letI : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite
  exact FiniteDimensional.finiteDimensional_pi' ℝ (fun _ : Fin n => ℂ)

variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

def kahlerRealDz (j : Fin n) : V →L[ℝ] ℂ := ContinuousLinearMap.proj (R:=ℝ) j

def kahlerRealDzbar (j : Fin n) : V →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (kahlerRealDz j)

theorem kahler_coord_real_fderiv (j : Fin n) (z : V) :
    fderiv ℝ (fun w : V => w j) z = kahlerRealDz j := by
  let L := kahlerRealDz j
  exact (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=V) (F:=ℂ) (x:=z) L).fderiv

theorem kahler_conj_coord_real_fderiv (j : Fin n) (z : V) :
    fderiv ℝ (fun w : V => conj (w j)) z = kahlerRealDzbar j := by
  let L := kahlerRealDzbar j
  exact (ContinuousLinearMap.hasFDerivAt (𝕜:=ℝ) (E:=V) (F:=ℂ) (x:=z) L).fderiv

def kahlerSignedNativeCovector {mu : ℂ} (L : V →L[ℝ] ℂ) (h : ∀ u : V, L (J u) = mu * L u) :
    NativeCotangentType V J mu := by
  let d := cxCovectorAdjunction V L.toLinearMap
  let q := (cxNativeCotangentCompare V).symm d
  refine ⟨q,(cx_native_cotangent_type_iff V J mu q).2 ?_⟩
  have hd : cxNativeCotangentCompare V q = d := (cxNativeCotangentCompare V).apply_symm_apply d
  rw [hd]
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    change (cxCovectorAdjunction V L.toLinearMap) (cxExtend V (J).toLinearMap (c ⊗ₜ[ℝ] u)) =
      mu * (cxCovectorAdjunction V L.toLinearMap) (c ⊗ₜ[ℝ] u)
    rw [cx_extend_tmul,cx_covector_adjunction_tmul,cx_covector_adjunction_tmul]
    change c * L (J u) = mu * (c * L u)
    rw [h]
    ring
  | add u v hu hv => simp only [map_add,hu,hv,mul_add]

theorem kahlerSignedNativeCovector_eval_real {mu : ℂ} (L : V →L[ℝ] ℂ)
    (h : ∀ u : V, L (J u) = mu * L u) (u : V) :
    cxNativeCotangentCompare V (kahlerSignedNativeCovector L h : NativeComplexCotangent V)
      (realLift V u) = L u := by
  change cxNativeCotangentCompare V ((cxNativeCotangentCompare V).symm
    (cxCovectorAdjunction V L.toLinearMap)) (realLift V u) = L u
  rw [LinearEquiv.apply_symm_apply,cx_real_lift_apply,cx_covector_adjunction_tmul,one_mul]
  rfl

def nativeKahlerDz (j : Fin n) : NativeCotangentType V J Complex.I :=
  kahlerSignedNativeCovector (kahlerRealDz j) (fun _ => rfl)

def nativeKahlerDzbar (j : Fin n) : NativeCotangentType V J (-Complex.I) :=
  kahlerSignedNativeCovector (kahlerRealDzbar j) (by
    intro u
    change conj (Complex.I * u j) = -Complex.I * conj (u j)
    rw [map_mul,Complex.conj_I])

theorem nativeKahlerDz_realValue (j : Fin n) (u : V) :
    cxNativeCotangentCompare V (nativeKahlerDz j : NativeComplexCotangent V) (realLift V u) = u j :=
  kahlerSignedNativeCovector_eval_real (kahlerRealDz j) _ u

theorem nativeKahlerDzbar_realValue (j : Fin n) (u : V) :
    cxNativeCotangentCompare V (nativeKahlerDzbar j : NativeComplexCotangent V) (realLift V u) =
      conj (u j) :=
  kahlerSignedNativeCovector_eval_real (kahlerRealDzbar j) _ u

def nativeKahlerCoordinateWedge (j k : Fin n) : ActualAltTwo (Cx V) :=
  cxNativeWedge V J Complex.I (-Complex.I) (nativeKahlerDz j) (nativeKahlerDzbar k)

theorem nativeKahlerCoordinateWedge_realValue (j k : Fin n) (u v : V) :
    altTwoEval (nativeKahlerCoordinateWedge j k) (realLift V u) (realLift V v) =
      u j * conj (v k) - v j * conj (u k) := by
  simp only [nativeKahlerCoordinateWedge,cxNativeWedge,altTwo_covector_wedge_eval,
    nativeKahlerDz_realValue,nativeKahlerDzbar_realValue]

#print axioms kahler_coord_real_fderiv
#print axioms kahler_conj_coord_real_fderiv
#print axioms kahlerSignedNativeCovector_eval_real
#print axioms nativeKahlerDz_realValue
#print axioms nativeKahlerDzbar_realValue
#print axioms nativeKahlerCoordinateWedge_realValue

end CannasHarness.Ch17ActualKahlerChart

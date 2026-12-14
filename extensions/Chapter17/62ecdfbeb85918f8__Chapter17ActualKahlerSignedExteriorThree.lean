import CannasHarness.Chapter17ActualKahlerExteriorCoefficientDerivative
import CannasHarness.Chapter14ActualAltTypedBasisGrouping

/-! Genuine degree-three mixed determinant wedges; in the (1,2) term
the negative coefficient differential precedes dz in the actual
exterior derivative, so the printed positive-first indexing has a minus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1450000

noncomputable section
open Set Function
open scoped TensorProduct Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17KahlerSeparate
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

def kahlerThreeArgs {X : Type*} (u v w : X) : Fin 3 → X := ![u,v,w]

theorem kahlerThreeArgs_eta {X : Type*} (t : Fin 3 → X) :
    kahlerThreeArgs (t 0) (t 1) (t 2) = t := by
  funext j
  fin_cases j <;> rfl

theorem kahler_det_wedge3_cyclic {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f g h : W →ₗ[ℂ] ℂ) (u v w : W) :
    cxDetWedge ![f,g,h] (kahlerThreeArgs u v w) =
      f u * (g v * h w - g w * h v) - f v * (g u * h w - g w * h u) +
        f w * (g u * h v - g v * h u) := by
  rw [cx_det_wedge_apply,Matrix.det_fin_three]
  change f u * g v * h w - f u * h v * g w - g u * f v * h w + g u * h v * f w +
    h u * f v * g w - h u * g v * f w = _
  ring

/-- A complex alternating three-form is already determined by its
values on actual real lifts of three arguments. -/
theorem kahlerAltThree_ext_of_realLifts {W : Type*} [AddCommGroup W] [Module ℝ W]
    {f g : ActualAlt (Fin 3) (Cx W)}
    (h : ∀ u v w : W, f (kahlerThreeArgs (realLift W u) (realLift W v) (realLift W w)) =
      g (kahlerThreeArgs (realLift W u) (realLift W v) (realLift W w))) : f = g := by
  let b := Module.Free.chooseBasis ℝ W
  apply cx_alt_eq_of_basis_tuple_eval (b.baseChange ℂ)
  intro x
  simp only [Module.Basis.baseChange_apply,← cx_real_lift_apply]
  let T : Fin 3 → Cx W := fun i => realLift W (b (x i))
  change f T = g T
  rw [← kahlerThreeArgs_eta T]
  exact h (b (x 0)) (b (x 1)) (b (x 2))

variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

def kahlerRealDerivativeCx (D : V →L[ℝ] ℂ) : TensorDual V :=
  cxCovectorAdjunction V D.toLinearMap

theorem kahlerRealDerivativeCx_on_real (D : V →L[ℝ] ℂ) (u : V) :
    kahlerRealDerivativeCx D (realLift V u) = D u := by
  unfold kahlerRealDerivativeCx
  rw [cx_real_lift_apply,cx_covector_adjunction_tmul,one_mul]
  rfl

def kahlerExteriorTermRealValue (D : V →L[ℝ] ℂ) (j k : Fin n) (u v w : V) : ℂ :=
  D u * kahlerWedgeCoordinateValue j k v w - D v * kahlerWedgeCoordinateValue j k u w +
    D w * kahlerWedgeCoordinateValue j k u v

theorem kahlerExteriorTerm_parts (D : V →L[ℝ] ℂ) (j k : Fin n) (u v w : V) :
    kahlerExteriorTermRealValue D j k u v w =
      kahlerExteriorTermRealValue (kahlerDzPart D) j k u v w +
      kahlerExteriorTermRealValue (kahlerDbarPart D) j k u v w := by
  unfold kahlerExteriorTermRealValue
  rw [← kahler_dz_dbar_sum D u,← kahler_dz_dbar_sum D v,← kahler_dz_dbar_sum D w]
  ring

def kahlerWholeDerivativeTerm (D : V →L[ℝ] ℂ) (j k : Fin n) : ActualAlt (Fin 3) (Cx V) :=
  cxDetWedge ![kahlerRealDerivativeCx D,
    cxNativeCotangentCompare V (nativeKahlerDz j : NativeComplexCotangent V),
    cxNativeCotangentCompare V (nativeKahlerDzbar k : NativeComplexCotangent V)]

theorem kahlerWholeDerivativeTerm_real (D : V →L[ℝ] ℂ) (j k : Fin n) (u v w : V) :
    kahlerWholeDerivativeTerm D j k (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
      kahlerExteriorTermRealValue D j k u v w := by
  simp only [kahlerWholeDerivativeTerm,kahler_det_wedge3_cyclic,kahlerRealDerivativeCx_on_real,
    nativeKahlerDz_realValue,nativeKahlerDzbar_realValue,kahlerExteriorTermRealValue,
    kahlerWedgeCoordinateValue]

def kahlerPositiveThreeTerm (D : V →L[ℝ] ℂ) (j k : Fin n) : ActualAlt (Fin 3) (Cx V) :=
  cxNativeMixedWedgeOnFin V J (p:=2) (q:=1)
    ![kahlerNativeDzOfDerivative D,nativeKahlerDz j] ![nativeKahlerDzbar k]

def kahlerNegativeThreeTerm (D : V →L[ℝ] ℂ) (j k : Fin n) : ActualAlt (Fin 3) (Cx V) :=
  -cxNativeMixedWedgeOnFin V J (p:=1) (q:=2)
    ![nativeKahlerDz j] ![kahlerNativeDbarOfDerivative D,nativeKahlerDzbar k]

theorem kahlerPositiveThreeTerm_grade (D : V →L[ℝ] ℂ) (j k : Fin n) :
    kahlerPositiveThreeTerm D j k ∈ cxNativeExactGrade V J (2 : Fin 4) :=
  cx_native_grade_from_any_reindex V J (2 : Fin 4) finSumFinEquiv _
    (cx_native_mixed_wedge_mem V J
      ![kahlerNativeDzOfDerivative D,nativeKahlerDz j] ![nativeKahlerDzbar k])

theorem kahlerNegativeThreeTerm_grade (D : V →L[ℝ] ℂ) (j k : Fin n) :
    kahlerNegativeThreeTerm D j k ∈ cxNativeExactGrade V J (1 : Fin 4) :=
  Submodule.neg_mem _ (cx_native_grade_from_any_reindex V J (1 : Fin 4) finSumFinEquiv _
    (cx_native_mixed_wedge_mem V J
      ![nativeKahlerDz j] ![kahlerNativeDbarOfDerivative D,nativeKahlerDzbar k]))

theorem kahlerPositiveThreeTerm_det (D : V →L[ℝ] ℂ) (j k : Fin n) :
    kahlerPositiveThreeTerm D j k = cxDetWedge
      ![cxNativeCotangentCompare V (kahlerNativeDzOfDerivative D : NativeComplexCotangent V),
        cxNativeCotangentCompare V (nativeKahlerDz j : NativeComplexCotangent V),
        cxNativeCotangentCompare V (nativeKahlerDzbar k : NativeComplexCotangent V)] := by
  unfold kahlerPositiveThreeTerm cxNativeMixedWedgeOnFin cxNativeMixedWedge
  rw [cx_det_wedge_reindex]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem kahlerNegativeThreeTerm_det (D : V →L[ℝ] ℂ) (j k : Fin n) :
    kahlerNegativeThreeTerm D j k = -cxDetWedge
      ![cxNativeCotangentCompare V (nativeKahlerDz j : NativeComplexCotangent V),
        cxNativeCotangentCompare V (kahlerNativeDbarOfDerivative D : NativeComplexCotangent V),
        cxNativeCotangentCompare V (nativeKahlerDzbar k : NativeComplexCotangent V)] := by
  unfold kahlerNegativeThreeTerm cxNativeMixedWedgeOnFin cxNativeMixedWedge
  rw [cx_det_wedge_reindex]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem kahlerPositiveThreeTerm_real (D : V →L[ℝ] ℂ) (j k : Fin n) (u v w : V) :
    kahlerPositiveThreeTerm D j k (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
      kahlerExteriorTermRealValue (kahlerDzPart D) j k u v w := by
  rw [kahlerPositiveThreeTerm_det]
  simp only [kahler_det_wedge3_cyclic,kahlerNativeDzOfDerivative_value,nativeKahlerDz_realValue,
    nativeKahlerDzbar_realValue,kahlerExteriorTermRealValue,kahlerWedgeCoordinateValue]

theorem kahlerNegativeThreeTerm_real (D : V →L[ℝ] ℂ) (j k : Fin n) (u v w : V) :
    kahlerNegativeThreeTerm D j k (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
      kahlerExteriorTermRealValue (kahlerDbarPart D) j k u v w := by
  rw [kahlerNegativeThreeTerm_det]
  simp only [AlternatingMap.neg_apply,kahler_det_wedge3_cyclic,
    kahlerNativeDbarOfDerivative_value,nativeKahlerDz_realValue,nativeKahlerDzbar_realValue,
    kahlerExteriorTermRealValue,kahlerWedgeCoordinateValue]
  ring

#print axioms kahler_det_wedge3_cyclic
#print axioms kahlerAltThree_ext_of_realLifts
#print axioms kahlerRealDerivativeCx_on_real
#print axioms kahlerExteriorTerm_parts
#print axioms kahlerWholeDerivativeTerm_real
#print axioms kahlerPositiveThreeTerm_grade
#print axioms kahlerNegativeThreeTerm_grade
#print axioms kahlerPositiveThreeTerm_det
#print axioms kahlerNegativeThreeTerm_det
#print axioms kahlerPositiveThreeTerm_real
#print axioms kahlerNegativeThreeTerm_real

end CannasHarness.Ch17KahlerSeparate

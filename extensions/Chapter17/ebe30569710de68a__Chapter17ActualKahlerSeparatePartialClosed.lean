import CannasHarness.Chapter17ActualKahlerSignedExteriorThree
import CannasHarness.Chapter14ActualComplexGradePullback

/-! The two explicitly computed coordinate operators are the genuine
degree-three bidegree projections of the exterior derivative of the
same native input. Bidegree independence then proves both vanish. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1650000

noncomputable section
open Set Function Filter
open scoped TensorProduct Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17KahlerSeparate
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "J" => modelJ V

def kahlerActualComplexExterior (K : NativeKahlerTensor V M) (a : M) (z : V) :
    ActualAlt (Fin 3) (Cx V) :=
  (Complex.I / 2) • ∑ j, ∑ k, kahlerWholeDerivativeTerm (kahlerActualCoefficientDerivative K a z j k) j k

def kahlerActualPartial (K : NativeKahlerTensor V M) (a : M) (z : V) :
    ActualAlt (Fin 3) (Cx V) :=
  (Complex.I / 2) • ∑ j, ∑ k, kahlerPositiveThreeTerm (kahlerActualCoefficientDerivative K a z j k) j k

def kahlerActualDbar (K : NativeKahlerTensor V M) (a : M) (z : V) :
    ActualAlt (Fin 3) (Cx V) :=
  (Complex.I / 2) • ∑ j, ∑ k, kahlerNegativeThreeTerm (kahlerActualCoefficientDerivative K a z j k) j k

theorem kahlerAltThree_eval_sum {ι : Type*} (s : Finset ι) (f : ι → ActualAlt (Fin 3) (Cx V))
    (x : Fin 3 → Cx V) : (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x :=
  map_sum (cxAltEvalLinear x) f s

theorem kahlerActualComplexExterior_on_real (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (u v w : V) :
    kahlerActualComplexExterior K a z (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
      (chartCyclicExterior (nativeChartPairing K.omega a) z u v w : ℂ) := by
  simp only [kahlerActualComplexExterior,AlternatingMap.smul_apply,kahlerAltThree_eval_sum,
    smul_eq_mul,kahlerWholeDerivativeTerm_real,kahlerExteriorTermRealValue]
  exact (kahlerActual_chartExterior_coefficient_formula K a z hz u v w).symm

theorem kahlerActualComplexExterior_unique (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) (f : ActualAlt (Fin 3) (Cx V))
    (hf : ∀ u v w : V, f (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
      (chartCyclicExterior (nativeChartPairing K.omega a) z u v w : ℂ)) :
    f = kahlerActualComplexExterior K a z := by
  apply kahlerAltThree_ext_of_realLifts
  intro u v w
  rw [hf,kahlerActualComplexExterior_on_real K a z hz]

theorem kahlerActualPartial_grade (K : NativeKahlerTensor V M) (a : M) (z : V) :
    kahlerActualPartial K a z ∈ cxNativeExactGrade V J (2 : Fin 4) := by
  unfold kahlerActualPartial
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact kahlerPositiveThreeTerm_grade _ _ _

theorem kahlerActualDbar_grade (K : NativeKahlerTensor V M) (a : M) (z : V) :
    kahlerActualDbar K a z ∈ cxNativeExactGrade V J (1 : Fin 4) := by
  unfold kahlerActualDbar
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  exact kahlerNegativeThreeTerm_grade _ _ _

theorem kahlerActualComplexExterior_split (K : NativeKahlerTensor V M) (a : M) (z : V) :
    kahlerActualComplexExterior K a z = kahlerActualPartial K a z + kahlerActualDbar K a z := by
  apply kahlerAltThree_ext_of_realLifts
  intro u v w
  simp only [kahlerActualComplexExterior,kahlerActualPartial,kahlerActualDbar,
    AlternatingMap.add_apply,AlternatingMap.smul_apply,kahlerAltThree_eval_sum,smul_eq_mul,
    kahlerWholeDerivativeTerm_real,kahlerPositiveThreeTerm_real,kahlerNegativeThreeTerm_real]
  let d := kahlerActualCoefficientDerivative K a z
  have hs : (∑ j, ∑ k, kahlerExteriorTermRealValue (d j k) j k u v w) =
      ∑ j, ∑ k, (kahlerExteriorTermRealValue (kahlerDzPart (d j k)) j k u v w +
        kahlerExteriorTermRealValue (kahlerDbarPart (d j k)) j k u v w) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    exact kahlerExteriorTerm_parts _ _ _ _ _ _
  rw [show (∑ j, ∑ k, kahlerExteriorTermRealValue (kahlerActualCoefficientDerivative K a z j k) j k u v w) =
      ∑ j, ∑ k, (kahlerExteriorTermRealValue (kahlerDzPart (d j k)) j k u v w +
        kahlerExteriorTermRealValue (kahlerDbarPart (d j k)) j k u v w) from hs]
  simp only [Finset.sum_add_distrib,mul_add]; rfl

theorem kahlerGradeThreeSum_single (p : Fin 4) (w : cxNativeExactGrade V J p) :
    cxNativeGradeSum V J 3 (Pi.single p w) = w.val := by
  change (∑ r, ((Pi.single p w : cxNativeGradeFamily V J 3) r).val) = w.val
  rw [Fintype.sum_eq_single p]
  · simp
  · intro r hr
    rw [Pi.single_eq_of_ne hr,Submodule.coe_zero]

def kahlerActualExteriorGrades (K : NativeKahlerTensor V M) (a : M) (z : V) :
    cxNativeGradeFamily V J 3 :=
  Pi.single (2 : Fin 4) ⟨kahlerActualPartial K a z,kahlerActualPartial_grade K a z⟩ +
  Pi.single (1 : Fin 4) ⟨kahlerActualDbar K a z,kahlerActualDbar_grade K a z⟩

theorem kahlerActualExteriorGrades_exact (K : NativeKahlerTensor V M) (a : M) (z : V) :
    cxNativeGradeDecomposition V J 3 kahlerLocalJ_sq (kahlerActualComplexExterior K a z) =
      kahlerActualExteriorGrades K a z := by
  have hE : cxNativeGradeSum V J 3 (kahlerActualExteriorGrades K a z) =
      kahlerActualComplexExterior K a z := by
    rw [kahlerActualExteriorGrades,map_add,kahlerGradeThreeSum_single,kahlerGradeThreeSum_single]
    exact (kahlerActualComplexExterior_split K a z).symm
  have hr : cxNativeGradeSum V J 3
      (cxNativeGradeDecomposition V J 3 kahlerLocalJ_sq (kahlerActualComplexExterior K a z)) =
        kahlerActualComplexExterior K a z :=
    cx_native_grade_decomposition_recovers V J 3 kahlerLocalJ_sq _
  exact cx_grade_sum_injective V J 3 kahlerLocalJ_sq (hr.trans hE.symm)

theorem kahlerActualPartial_is_projection (K : NativeKahlerTensor V M) (a : M) (z : V) :
    cxNativeTypeProjection V J kahlerLocalJ_sq (2 : Fin 4) (kahlerActualComplexExterior K a z) =
      kahlerActualPartial K a z := by
  rw [cx_native_type_projection_apply,kahlerActualExteriorGrades_exact]
  simp [kahlerActualExteriorGrades]

theorem kahlerActualDbar_is_projection (K : NativeKahlerTensor V M) (a : M) (z : V) :
    cxNativeTypeProjection V J kahlerLocalJ_sq (1 : Fin 4) (kahlerActualComplexExterior K a z) =
      kahlerActualDbar K a z := by
  rw [cx_native_type_projection_apply,kahlerActualExteriorGrades_exact]
  simp [kahlerActualExteriorGrades]

theorem kahlerActualComplexExterior_zero (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) : kahlerActualComplexExterior K a z = 0 := by
  apply kahlerAltThree_ext_of_realLifts
  intro u v w
  rw [kahlerActualComplexExterior_on_real K a z hz,K.closed a z hz u v w]; rfl

/-- The two actual coordinate Dolbeault components of this supplied
closed form are zero, not merely their sum. -/
theorem kahlerActualSeparate_closed (K : NativeKahlerTensor V M) (a : M) (z : V)
    (hz : z ∈ (chartAt V a).target) :
    kahlerActualPartial K a z = 0 ∧ kahlerActualDbar K a z = 0 := by
  have h := kahlerActualComplexExterior_zero K a z hz
  constructor
  · rw [← kahlerActualPartial_is_projection K a z,h,map_zero]
  · rw [← kahlerActualDbar_is_projection K a z,h,map_zero]

#print axioms kahlerActualComplexExterior_on_real
#print axioms kahlerActualComplexExterior_unique
#print axioms kahlerActualPartial_grade
#print axioms kahlerActualDbar_grade
#print axioms kahlerActualComplexExterior_split
#print axioms kahlerGradeThreeSum_single
#print axioms kahlerActualExteriorGrades_exact
#print axioms kahlerActualPartial_is_projection
#print axioms kahlerActualDbar_is_projection
#print axioms kahlerActualComplexExterior_zero
#print axioms kahlerActualSeparate_closed

end CannasHarness.Ch17KahlerSeparate

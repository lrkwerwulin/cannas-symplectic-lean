import CannasHarness.Chapter14ActualNativeDolbeaultQuotient

/-!
# The exact native zero-form carrier is the space of scalar coefficients

A zero-form is specified by its actual value on the empty tuple.
Changing real tangent coordinates leaves this value unchanged. The
existing native coefficient smoothness is precisely smoothness of the
scalar chart functions, and the genuine zero grade imposes no constraint.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1090000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]

def cxActualNativeScalarInChart (a : M) (f : M → ℂ) (y : E) : ℂ :=
  f ((chartAt E a).symm y)

def cxActualNativeScalarChartSmooth (f : M → ℂ) : Prop :=
  ∀ a : M, ContDiffOn ℝ ∞ (cxActualNativeScalarInChart E M a f) (chartAt E a).target

def cxActualNativeScalarChartSmoothSpace : Submodule ℂ (M → ℂ) where
  carrier := {f | cxActualNativeScalarChartSmooth E M f}
  zero_mem' := by
    intro a
    exact contDiffOn_const
  add_mem' hu hv := by
    intro a
    exact (hu a).add (hv a)
  smul_mem' c _ hw := by
    intro a
    exact (hw a).const_smul c

def cxActualNativeZeroValue (w : cxNativeAltField E M 0) (x : M) : ℂ :=
  w x Fin.elim0

def cxActualNativeScalarAsZero (f : M → ℂ) : cxNativeAltField E M 0 :=
  fun x => AlternatingMap.constOfIsEmpty ℂ _ (Fin 0) (f x)

theorem cx_actual_native_zero_values_injective :
    Function.Injective (cxActualNativeZeroValue E M) := by
  intro u w h
  funext x
  ext v
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  rw [hv]
  exact congrFun h x

def cxActualNativeScalarZeroLinearEquiv : (M → ℂ) ≃ₗ[ℂ] cxNativeAltField E M 0 where
  toFun := cxActualNativeScalarAsZero E M
  invFun := cxActualNativeZeroValue E M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := cx_actual_native_zero_values_injective E M rfl

theorem cx_actual_native_zero_value_chart (a : M) (w : cxNativeAltField E M 0)
    (y : E) (v : Fin 0 → Cx E) :
    cxActualAtlasFormInChart E M a w y v =
      cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w) y := by
  change w ((chartAt E a).symm y) _ = w ((chartAt E a).symm y) Fin.elim0
  exact congrArg (w ((chartAt E a).symm y)) (Subsingleton.elim _ _)

theorem cx_actual_native_zero_smooth_iff (w : cxNativeAltField E M 0) :
    cxNativeAtlasCoeffRegular E M ∞ w ↔
      cxActualNativeScalarChartSmooth E M (cxActualNativeZeroValue E M w) := by
  constructor
  · intro h a
    exact (h a Fin.elim0).congr (fun y _ =>
      (cx_actual_native_zero_value_chart E M a w y Fin.elim0).symm)
  · intro h a v
    exact (h a).congr (fun y _ => cx_actual_native_zero_value_chart E M a w y v)

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_zero_grade_all (w : cxNativeAltField E M 0) (x : M) :
    w x ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E)
      (cxActualNativeBidegreePositive 0 0) := by
  let J : E →L[ℝ] E := cxInducedComplexAtlasJ E M x
  apply (cx_native_exact_grade_iff_kernel_tuple_support E J
    (cx_induced_complex_atlas_J_square E M x) (cxActualNativeBidegreePositive 0 0) (w x)).mpr
  intro _ s _ _ hs
  exact (hs (by simp [Finset.eq_empty_of_isEmpty s, cxActualNativeBidegreePositive])).elim

def cxActualNativeSmoothScalarZeroEquiv :
    cxActualNativeScalarChartSmoothSpace E M ≃ₗ[ℂ] cxActualNativeSmoothBidegree E M 0 0 where
  toFun f :=
    ⟨cxActualNativeScalarAsZero E M f.val,
      ⟨(cx_actual_native_zero_smooth_iff E M _).mpr f.property,
        cx_actual_native_zero_grade_all E M _⟩⟩
  invFun w := ⟨cxActualNativeZeroValue E M w.val,
    (cx_actual_native_zero_smooth_iff E M w.val).mp w.property.1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv _ := Subtype.ext rfl
  right_inv w := Subtype.ext ((cxActualNativeScalarZeroLinearEquiv E M).right_inv w.val)

end

#print axioms cxActualNativeScalarChartSmoothSpace
#print axioms cxActualNativeScalarZeroLinearEquiv
#print axioms cx_actual_native_zero_value_chart
#print axioms cx_actual_native_zero_smooth_iff
#print axioms cx_actual_native_zero_grade_all
#print axioms cxActualNativeSmoothScalarZeroEquiv

end CannasHarness.Chapter14ActualComplexification

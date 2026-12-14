import CannasHarness.Chapter14ActualComplexAtlasSmoothCoefficients
import Mathlib.Algebra.DirectSum.Module

/-!
# Actual coefficient-smooth fields split into their exact native types

The carrier is a submodule of the very same dependent complexified tangent
alternating fields. A type section additionally takes its values in the
true determinant type subspace. The displayed linear equivalence is
witnessed by the established intrinsic projections and their true sum.
It is not a claim about a stock manifold structure on the total space.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold BigOperators DirectSum
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

def cxNativeCoeffSections (n : ℕ∞ω) (k : ℕ) : Submodule ℂ (cxNativeAltField E M k) where
  carrier := {w | cxNativeAtlasCoeffRegular E M n w}
  zero_mem' := by
    intro a v
    simpa [cxActualAtlasFormInChart, cxNativeAtlasCoordinates] using
      (contDiffOn_const (c := (0 : ℂ)) (s := (chartAt E a).target) :
        ContDiffOn ℝ n (fun _ : E => (0 : ℂ)) (chartAt E a).target)
  add_mem' := by
    intro u w hu hw a v
    have h := (hu a v).add (hw a v)
    simpa [cxActualAtlasFormInChart, cxNativeAtlasCoordinates, map_add, AlternatingMap.add_apply] using h
  smul_mem' := by
    intro c w hw a v
    have h := (hw a v).const_smul c
    simpa [cxActualAtlasFormInChart, cxNativeAtlasCoordinates, map_smul, AlternatingMap.smul_apply] using h

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) 1 M]

def cxNativeCoeffTypeSections (n : ℕ∞ω) (k : ℕ) (p : Fin (k+1)) :
    Submodule ℂ (cxNativeAltField E M k) where
  carrier := {w | w ∈ cxNativeCoeffSections E M n k ∧
    ∀ x : M, w x ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) p}
  zero_mem' := ⟨(cxNativeCoeffSections E M n k).zero_mem, fun _ => Submodule.zero_mem _⟩
  add_mem' := fun hu hw =>
    ⟨(cxNativeCoeffSections E M n k).add_mem hu.1 hw.1,
      fun x => Submodule.add_mem _ (hu.2 x) (hw.2 x)⟩
  smul_mem' := fun c _ hw =>
    ⟨(cxNativeCoeffSections E M n k).smul_mem c hw.1,
      fun x => Submodule.smul_mem _ c (hw.2 x)⟩

abbrev cxNativeCoeffTypeFamily (n : ℕ∞ω) (k : ℕ) :=
  (p : Fin (k+1)) → cxNativeCoeffTypeSections E M n k p

def cxNativeCoeffTypeProjection {n : ℕ∞ω} {k : ℕ} (p : Fin (k+1))
    (w : cxNativeCoeffSections E M n k) : cxNativeCoeffTypeSections E M n k p :=
  ⟨cxActualAtlasFieldProjection E M p w.val,
    ⟨cx_native_atlas_true_projection_coefficient_regular E M n p w.val w.property,
      fun x => (cxNativeGradeDecomposition E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E)
        k (cx_induced_complex_atlas_J_square E M x) (w.val x) p).property⟩⟩

def cxNativeCoeffTypeSum (n : ℕ∞ω) (k : ℕ) :
    cxNativeCoeffTypeFamily E M n k →ₗ[ℂ] cxNativeCoeffSections E M n k where
  toFun a := ⟨∑ p, (a p).val,
    (cxNativeCoeffSections E M n k).sum_mem (fun p _ => (a p).property.1)⟩
  map_add' a b := by
    apply Subtype.ext
    change (∑ p, ((a p).val + (b p).val)) = ∑ p, (a p).val + ∑ p, (b p).val
    exact Finset.sum_add_distrib
  map_smul' c a := by
    apply Subtype.ext
    change (∑ p, c • (a p).val) = c • ∑ p, (a p).val
    rw [Finset.smul_sum]

theorem cx_native_coeff_type_sum_projected {n : ℕ∞ω} {k : ℕ}
    (w : cxNativeCoeffSections E M n k) :
    cxNativeCoeffTypeSum E M n k (fun p => cxNativeCoeffTypeProjection E M p w) = w := by
  apply Subtype.ext
  funext x
  change ((∑ p : Fin (k+1), cxActualAtlasFieldProjection E M p w.val) x) = w.val x
  rw [Finset.sum_apply]
  exact cx_native_grade_decomposition_recovers E (cxInducedComplexAtlasJ E M x)
    k (cx_induced_complex_atlas_J_square E M x) (w.val x)

theorem cx_native_coeff_type_sum_injective (n : ℕ∞ω) (k : ℕ) :
    Function.Injective (cxNativeCoeffTypeSum E M n k) := by
  intro a b h
  have hv : (∑ p, (a p).val) = ∑ p, (b p).val := congrArg Subtype.val h
  funext p
  apply Subtype.ext
  funext x
  let J : E →L[ℝ] E := cxInducedComplexAtlasJ E M x
  let A : cxNativeGradeFamily E J k := fun q => ⟨(a q).val x, (a q).property.2 x⟩
  let B : cxNativeGradeFamily E J k := fun q => ⟨(b q).val x, (b q).property.2 x⟩
  have hh : cxNativeGradeSum E J k A = cxNativeGradeSum E J k B := by
    change (∑ q, (a q).val x) = ∑ q, (b q).val x
    simpa only [Finset.sum_apply] using congrFun hv x
  have hAB := cx_grade_sum_injective E J k (cx_induced_complex_atlas_J_square E M x) hh
  exact congrArg Subtype.val (congrFun hAB p)

def cxNativeCoeffTypeDecomposition (n : ℕ∞ω) (k : ℕ) :
    cxNativeCoeffSections E M n k ≃ₗ[ℂ] cxNativeCoeffTypeFamily E M n k :=
  (LinearEquiv.ofBijective (cxNativeCoeffTypeSum E M n k)
    ⟨cx_native_coeff_type_sum_injective E M n k,
      fun w => ⟨_, cx_native_coeff_type_sum_projected E M w⟩⟩).symm

theorem cx_native_coeff_type_decomposition_is_actual_projection {n : ℕ∞ω} {k : ℕ}
    (w : cxNativeCoeffSections E M n k) :
    cxNativeCoeffTypeDecomposition E M n k w = fun p => cxNativeCoeffTypeProjection E M p w := by
  apply cx_native_coeff_type_sum_injective E M n k
  rw [cx_native_coeff_type_sum_projected]
  exact (cxNativeCoeffTypeDecomposition E M n k).symm_apply_apply w

/-- The same field decomposition with a literal finite direct-sum codomain. -/
def cxNativeCoeffTypeDirectSum (n : ℕ∞ω) (k : ℕ) :
    cxNativeCoeffSections E M n k ≃ₗ[ℂ]
      (⨁ p : Fin (k+1), cxNativeCoeffTypeSections E M n k p) :=
  (cxNativeCoeffTypeDecomposition E M n k).trans
    (DirectSum.linearEquivFunOnFintype ℂ (Fin (k+1))
      (fun p => cxNativeCoeffTypeSections E M n k p)).symm

theorem cx_native_coeff_type_direct_sum_component {n : ℕ∞ω} {k : ℕ}
    (w : cxNativeCoeffSections E M n k) (p : Fin (k+1)) :
    DirectSum.linearEquivFunOnFintype ℂ (Fin (k+1))
      (fun q => cxNativeCoeffTypeSections E M n k q)
      (cxNativeCoeffTypeDirectSum E M n k w) p = cxNativeCoeffTypeProjection E M p w := by
  let Q := DirectSum.linearEquivFunOnFintype ℂ (Fin (k+1))
    (fun q => cxNativeCoeffTypeSections E M n k q)
  change Q (Q.symm (cxNativeCoeffTypeDecomposition E M n k w)) p = _
  rw [LinearEquiv.apply_symm_apply, cx_native_coeff_type_decomposition_is_actual_projection]

theorem cx_native_coeff_type_unique {n : ℕ∞ω} {k : ℕ}
    (w : cxNativeCoeffSections E M n k) (a : cxNativeCoeffTypeFamily E M n k)
    (ha : (∑ p, (a p).val) = w.val) :
    a = fun p => cxNativeCoeffTypeProjection E M p w := by
  apply cx_native_coeff_type_sum_injective E M n k
  rw [cx_native_coeff_type_sum_projected]
  exact Subtype.ext ha

end

#print axioms cxNativeCoeffSections
#print axioms cxNativeCoeffTypeSections
#print axioms cxNativeCoeffTypeProjection
#print axioms cxNativeCoeffTypeSum
#print axioms cx_native_coeff_type_sum_projected
#print axioms cx_native_coeff_type_sum_injective
#print axioms cxNativeCoeffTypeDecomposition
#print axioms cx_native_coeff_type_decomposition_is_actual_projection
#print axioms cxNativeCoeffTypeDirectSum
#print axioms cx_native_coeff_type_direct_sum_component
#print axioms cx_native_coeff_type_unique

end CannasHarness.Chapter14ActualComplexification

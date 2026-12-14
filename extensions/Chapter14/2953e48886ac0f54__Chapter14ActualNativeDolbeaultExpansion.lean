import CannasHarness.Chapter14ActualNativeTypeProjectionOnPure
import Mathlib.Tactic.Abel

/-!
# Original three-type expansion of the same twice-applied exterior

The two mixed terms land at equal genuine grade indices, in general
written differently by the two compositions. The regrading map
preserves the exact native field, and the actual linear exterior is
expanded using the two previous verified type splittings.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

theorem cx_actual_native_cross_grade_eq {k : ℕ} (p : Fin (k+1)) :
    p.succ.castSucc = p.castSucc.succ :=
  Fin.ext rfl

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

def cxActualNativeRegradeLinear {r s : Fin (k+1)} (h : r=s) :
    cxNativeCoeffTypeSections E M ∞ k r →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ k s where
  toFun w := ⟨w.val, by rw [← h]; exact w.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

omit [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_actual_native_regrade_inclusion {r s : Fin (k+1)} (h : r=s)
    (w : cxNativeCoeffTypeSections E M ∞ k r) :
    cxActualNativeTypeInclusionLinear E M s (cxActualNativeRegradeLinear E M h w) =
      cxActualNativeTypeInclusionLinear E M r w :=
  Subtype.ext rfl

def cxActualNativeMixedDolbeaultLinear (p : Fin (k+1)) :
    cxNativeCoeffTypeSections E M ∞ k p →ₗ[ℂ]
      cxNativeCoeffTypeSections E M ∞ (k+2) p.succ.castSucc :=
  (cxActualNativeBarPartialLinear E M p.succ).comp (cxActualNativePartialLinear E M p) +
    (cxActualNativeRegradeLinear E M (cx_actual_native_cross_grade_eq p).symm).comp
      ((cxActualNativePartialLinear E M p.castSucc).comp (cxActualNativeBarPartialLinear E M p))

theorem cx_actual_native_mixed_dolbeault_inclusion (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeTypeInclusionLinear E M p.succ.castSucc
        (cxActualNativeMixedDolbeaultLinear E M p w) =
      cxActualNativeTypeInclusionLinear E M p.succ.castSucc
        (cxActualNativeBarPartialLinear E M p.succ (cxActualNativePartialLinear E M p w)) +
      cxActualNativeTypeInclusionLinear E M p.castSucc.succ
        (cxActualNativePartialLinear E M p.castSucc (cxActualNativeBarPartialLinear E M p w)) := by
  change cxActualNativeTypeInclusionLinear E M p.succ.castSucc
    (cxActualNativeBarPartialLinear E M p.succ (cxActualNativePartialLinear E M p w) +
      cxActualNativeRegradeLinear E M (cx_actual_native_cross_grade_eq p).symm
        (cxActualNativePartialLinear E M p.castSucc (cxActualNativeBarPartialLinear E M p w))) = _
  rw [map_add, cx_actual_native_regrade_inclusion]

theorem cx_actual_native_linear_exterior_pure_split (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeExteriorLinear E M k (cxActualNativeTypeInclusionLinear E M p w) =
      cxActualNativeTypeInclusionLinear E M p.castSucc (cxActualNativeBarPartialLinear E M p w) +
      cxActualNativeTypeInclusionLinear E M p.succ (cxActualNativePartialLinear E M p w) :=
  Subtype.ext (cx_actual_native_typed_exterior_is_sum E M w)

theorem cx_actual_native_dolbeault_expansion (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeExteriorLinear E M (k+1)
        (cxActualNativeExteriorLinear E M k (cxActualNativeTypeInclusionLinear E M p w)) =
      cxActualNativeTypeInclusionLinear E M p.castSucc.castSucc
        (cxActualNativeBarPartialLinear E M p.castSucc (cxActualNativeBarPartialLinear E M p w)) +
      cxActualNativeTypeInclusionLinear E M p.succ.castSucc
        (cxActualNativeMixedDolbeaultLinear E M p w) +
      cxActualNativeTypeInclusionLinear E M p.succ.succ
        (cxActualNativePartialLinear E M p.succ (cxActualNativePartialLinear E M p w)) := by
  let v := cxActualNativeBarPartialLinear E M p w
  let z := cxActualNativePartialLinear E M p w
  calc
    _ =
      (cxActualNativeTypeInclusionLinear E M p.castSucc.castSucc
          (cxActualNativeBarPartialLinear E M p.castSucc v) +
        cxActualNativeTypeInclusionLinear E M p.castSucc.succ
          (cxActualNativePartialLinear E M p.castSucc v)) +
      (cxActualNativeTypeInclusionLinear E M p.succ.castSucc
          (cxActualNativeBarPartialLinear E M p.succ z) +
        cxActualNativeTypeInclusionLinear E M p.succ.succ
          (cxActualNativePartialLinear E M p.succ z)) := by
      rw [cx_actual_native_linear_exterior_pure_split E M p w, map_add,
        cx_actual_native_linear_exterior_pure_split E M p.castSucc v,
        cx_actual_native_linear_exterior_pure_split E M p.succ z]
    _ = _ := by
      rw [cx_actual_native_mixed_dolbeault_inclusion E M p w]
      dsimp only [v, z]
      abel

end

#print axioms cxActualNativeRegradeLinear
#print axioms cxActualNativeMixedDolbeaultLinear
#print axioms cx_actual_native_mixed_dolbeault_inclusion
#print axioms cx_actual_native_linear_exterior_pure_split
#print axioms cx_actual_native_dolbeault_expansion

end CannasHarness.Chapter14ActualComplexification

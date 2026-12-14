import CannasHarness.Chapter14ActualNativeExteriorLinear
import CannasHarness.Chapter14ActualNativeTypedExteriorPair

/-!
# The same two smooth typed exterior components are complex-linear

Actual inclusion of a pure smooth section and the same intrinsic type
projection give bundled maps on the already verified native carriers.
The compositions recover the unchanged two BB functions definitionally.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ}

def cxActualNativeTypeInclusionLinear (p : Fin (k+1)) :
    cxNativeCoeffTypeSections E M ∞ k p →ₗ[ℂ] cxNativeCoeffSections E M ∞ k where
  toFun w := ⟨w.val,w.property.1⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def cxActualNativeTypeProjectionLinear (p : Fin (k+1)) :
    cxNativeCoeffSections E M ∞ k →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ k p where
  toFun := cxNativeCoeffTypeProjection E M p
  map_add' w z := by
    apply Subtype.ext
    funext x
    let J : E →L[ℝ] E := cxInducedComplexAtlasJ E M x
    exact map_add (cxNativeTypeProjection E J (cx_induced_complex_atlas_J_square E M x) p)
      (w.val x) (z.val x)
  map_smul' c w := by
    apply Subtype.ext
    funext x
    let J : E →L[ℝ] E := cxInducedComplexAtlasJ E M x
    exact map_smul (cxNativeTypeProjection E J (cx_induced_complex_atlas_J_square E M x) p)
      c (w.val x)

def cxActualNativePartialLinear (p : Fin (k+1)) :
    cxNativeCoeffTypeSections E M ∞ k p →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ (k+1) p.succ :=
  (cxActualNativeTypeProjectionLinear E M p.succ).comp
    ((cxActualNativeExteriorLinear E M k).comp (cxActualNativeTypeInclusionLinear E M p))

def cxActualNativeBarPartialLinear (p : Fin (k+1)) :
    cxNativeCoeffTypeSections E M ∞ k p →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ (k+1) p.castSucc :=
  (cxActualNativeTypeProjectionLinear E M p.castSucc).comp
    ((cxActualNativeExteriorLinear E M k).comp (cxActualNativeTypeInclusionLinear E M p))

@[simp] theorem cx_actual_native_partial_linear_apply (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativePartialLinear E M p w = cxActualNativePartial E M w := rfl

@[simp] theorem cx_actual_native_bar_partial_linear_apply (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeBarPartialLinear E M p w = cxActualNativeBarPartial E M w := rfl

theorem cx_actual_native_partial_complex_affine (p : Fin (k+1)) (c : ℂ)
    (w z : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativePartial E M (c • w + z) =
      c • cxActualNativePartial E M w + cxActualNativePartial E M z := by
  change cxActualNativePartialLinear E M p (c • w + z) =
    c • cxActualNativePartialLinear E M p w + cxActualNativePartialLinear E M p z
  rw [map_add, map_smul]

theorem cx_actual_native_bar_partial_complex_affine (p : Fin (k+1)) (c : ℂ)
    (w z : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeBarPartial E M (c • w + z) =
      c • cxActualNativeBarPartial E M w + cxActualNativeBarPartial E M z := by
  change cxActualNativeBarPartialLinear E M p (c • w + z) =
    c • cxActualNativeBarPartialLinear E M p w + cxActualNativeBarPartialLinear E M p z
  rw [map_add, map_smul]

end

#print axioms cxActualNativeTypeInclusionLinear
#print axioms cxActualNativeTypeProjectionLinear
#print axioms cxActualNativePartialLinear
#print axioms cxActualNativeBarPartialLinear
#print axioms cx_actual_native_partial_complex_affine
#print axioms cx_actual_native_bar_partial_complex_affine

end CannasHarness.Chapter14ActualComplexification

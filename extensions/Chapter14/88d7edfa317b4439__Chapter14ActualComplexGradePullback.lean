import CannasHarness.Chapter14ActualAltTypedDecomposition

/-!
# Pullback commutes with the actual pointwise type projections

Work on the AQ complexified argument spaces and the exact exterior-type
subspaces. Preservation of the two genuine kernels transports the exact
tuple support criterion. Uniqueness in the verified decomposition then
identifies each projection, not just its formal slot eigenvalue.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 580000
noncomputable section

open scoped BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section Pull
variable {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {ι : Type*}

def cxAltPull (L : X →ₗ[ℂ] Y) : ActualAlt ι Y →ₗ[ℂ] ActualAlt ι X where
  toFun w := w.compLinearMap L
  map_add' _ _ := AlternatingMap.ext fun _ => rfl
  map_smul' _ _ := AlternatingMap.ext fun _ => rfl

theorem cx_alt_pull_eval (L : X →ₗ[ℂ] Y) (w : ActualAlt ι Y) (v : ι → X) :
    cxAltPull L w v = w (fun j => L (v j)) :=
  rfl

theorem cx_alt_pull_id : cxAltPull (ι := ι) (LinearMap.id : X →ₗ[ℂ] X) = LinearMap.id := by
  apply LinearMap.ext
  intro w
  exact AlternatingMap.compLinearMap_id w

theorem cx_alt_pull_comp (L : X →ₗ[ℂ] Y) (K : Y →ₗ[ℂ] Z) :
    cxAltPull (ι := ι) (K.comp L) = (cxAltPull L).comp (cxAltPull K) :=
  LinearMap.ext (fun w => (AlternatingMap.compLinearMap_assoc w K L).symm)

theorem cx_intertwiner_preserves_type (A : X →ₗ[ℂ] X) (B : Y →ₗ[ℂ] Y) (L : X →ₗ[ℂ] Y)
    (h : ∀ z, L (A z) = B (L z)) (mu : ℂ) {z : X} (hz : z ∈ cxType A mu) :
    L z ∈ cxType B mu := by
  apply (cx_type_mem_iff B mu _).mpr
  rw [← h z, (cx_type_mem_iff A mu z).mp hz, map_smul]

end Pull

section Native
variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (JV : V →L[ℝ] V) (JW : W →L[ℝ] W) (hJV : ∀ z, JV (JV z) = -z)
variable {k : ℕ} (L : Cx V →ₗ[ℂ] Cx W)
  (hL : ∀ z, L (cxExtend V JV.toLinearMap z) = cxExtend W JW.toLinearMap (L z))

include hJV hL in
theorem cx_native_grade_pull_mem (p : Fin (k+1)) {w : ActualAlt (Fin k) (Cx W)}
    (hw : w ∈ cxNativeExactGrade W JW p) :
    cxAltPull L w ∈ cxNativeExactGrade V JV p := by
  apply (cx_native_exact_grade_iff_kernel_tuple_support V JV hJV p _).mpr
  intro x s hp hn hs
  change w (fun i => L (x i)) = 0
  exact cx_native_exact_grade_wrong_count W JW p (fun i => L (x i)) s
    (fun i hi => cx_intertwiner_preserves_type _ _ L hL Complex.I (hp i hi))
    (fun i hi => cx_intertwiner_preserves_type _ _ L hL (-Complex.I) (hn i hi))
    hs hw

include hJV hL in
def cxNativeGradePullMap (p : Fin (k+1)) :
    cxNativeExactGrade W JW p →ₗ[ℂ] cxNativeExactGrade V JV p :=
  ((cxAltPull L).comp (cxNativeExactGrade W JW p).subtype).codRestrict _
    (fun w => cx_native_grade_pull_mem V W JV JW hJV L hL p w.property)

theorem cx_native_grade_pull_map_val (p : Fin (k+1)) (w : cxNativeExactGrade W JW p) :
    (cxNativeGradePullMap V W JV JW hJV L hL p w).val = cxAltPull L w.val := rfl

theorem cx_native_grade_pull_decompose (hJW : ∀ z, JW (JW z) = -z)
    (w : ActualAlt (Fin k) (Cx W)) :
    cxNativeGradeDecomposition V JV k hJV (cxAltPull L w) =
      fun p => cxNativeGradePullMap V W JV JW hJV L hL p (cxNativeGradeDecomposition W JW k hJW w p) := by
  apply cx_grade_sum_injective V JV k hJV
  change (∑ p, (cxNativeGradeDecomposition V JV k hJV (cxAltPull L w) p).val) =
    ∑ p, cxAltPull L (cxNativeGradeDecomposition W JW k hJW w p).val
  rw [cx_native_grade_decomposition_recovers V JV k hJV, ← map_sum,
    cx_native_grade_decomposition_recovers W JW k hJW]

end Native

section Projection
variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (JV : V →L[ℝ] V) (hJV : ∀ z, JV (JV z) = -z) {k : ℕ}

def cxNativeTypeProjection (p : Fin (k+1)) : ActualAlt (Fin k) (Cx V) →ₗ[ℂ] ActualAlt (Fin k) (Cx V) :=
  (cxNativeExactGrade V JV p).subtype.comp
    ((LinearMap.proj p).comp (cxNativeGradeDecomposition V JV k hJV).toLinearMap)

theorem cx_native_type_projection_apply (p : Fin (k+1)) (w : ActualAlt (Fin k) (Cx V)) :
    cxNativeTypeProjection V JV hJV p w = (cxNativeGradeDecomposition V JV k hJV w p).val :=
  rfl

variable (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (JW : W →L[ℝ] W) (hJW : ∀ z, JW (JW z) = -z)
  (L : Cx V →ₗ[ℂ] Cx W)
  (hL : ∀ z, L (cxExtend V JV.toLinearMap z) = cxExtend W JW.toLinearMap (L z))

include hL in
theorem cx_native_type_projection_natural (p : Fin (k+1)) :
    (cxNativeTypeProjection V JV hJV p).comp (cxAltPull L) =
      (cxAltPull L).comp (cxNativeTypeProjection W JW hJW p) := by
  apply LinearMap.ext
  intro w
  exact congrArg (fun a : cxNativeGradeFamily V JV k => (a p).val)
    (cx_native_grade_pull_decompose V W JV JW hJV L hL hJW w)

end Projection

#print axioms cxAltPull
#print axioms cx_alt_pull_eval
#print axioms cx_alt_pull_id
#print axioms cx_alt_pull_comp
#print axioms cx_intertwiner_preserves_type
#print axioms cx_native_grade_pull_mem
#print axioms cxNativeGradePullMap
#print axioms cx_native_grade_pull_map_val
#print axioms cx_native_grade_pull_decompose
#print axioms cxNativeTypeProjection
#print axioms cx_native_type_projection_apply
#print axioms cx_native_type_projection_natural

end CannasHarness.Chapter14ActualComplexification

import CannasHarness.Chapter14ActualDualTypeRestriction
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Literal complexification of continuous real cotangent fibers

The canonical pairing, on the actual complexification of continuous real
covectors, intertwines the true transpose of J with the transpose of its true
tangent scalar extension. It supplies the original pure type descriptions,
the two genuine dual-kernel identifications and their literal projections.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open scoped TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

abbrev NativeRealCotangent := V →L[ℝ] ℝ
abbrev NativeComplexCotangent := Cx (NativeRealCotangent V)

def cxNativeCotangentCompare : NativeComplexCotangent V ≃ₗ[ℂ] TensorDual V :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ)
    (LinearMap.toContinuousLinearMap : RealDual V ≃ₗ[ℝ] NativeRealCotangent V).symm).trans
    (cxCanonicalDual V)

theorem cx_native_cotangent_pair_tmul (a b : ℂ) (f : NativeRealCotangent V) (v : V) :
    cxNativeCotangentCompare V (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] v) = (a*b) * (f v : ℂ) :=
  cx_canonical_dual_tmul V a b f.toLinearMap v

def cxNativeRealTranspose (J : V →L[ℝ] V) :
    NativeRealCotangent V →ₗ[ℝ] NativeRealCotangent V :=
  ContinuousLinearMap.lcomp ℝ J

omit [FiniteDimensional ℝ V] in
theorem cx_native_real_transpose_apply (J : V →L[ℝ] V) (f : NativeRealCotangent V) :
    cxNativeRealTranspose V J f = f.comp J := rfl

omit [FiniteDimensional ℝ V] in
theorem cx_native_real_transpose_square (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (f : NativeRealCotangent V) :
    cxNativeRealTranspose V J (cxNativeRealTranspose V J f) = -f := by
  apply ContinuousLinearMap.ext
  intro v
  change f (J (J v)) = - f v
  rw [hJ, map_neg]

theorem cx_native_cotangent_intertwines (J : V →L[ℝ] V) (q : NativeComplexCotangent V) :
    cxNativeCotangentCompare V (cxExtend (NativeRealCotangent V) (cxNativeRealTranspose V J) q) =
      cxDualAction (cxExtend V J.toLinearMap) (cxNativeCotangentCompare V q) := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul a f =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro b v
    rw [cx_extend_tmul, cx_native_cotangent_pair_tmul, cx_dual_action_apply,
      cx_extend_tmul, cx_native_cotangent_pair_tmul]
    rfl
  | add u v hu hv => simp only [map_add, hu, hv]

abbrev cxNativeCotangentOperator (J : V →L[ℝ] V) :
    NativeComplexCotangent V →ₗ[ℂ] NativeComplexCotangent V :=
  cxExtend (NativeRealCotangent V) (cxNativeRealTranspose V J)

theorem cx_native_cotangent_type_iff (J : V →L[ℝ] V) (mu : ℂ) (q : NativeComplexCotangent V) :
    q ∈ cxType (cxNativeCotangentOperator V J) mu ↔
      ∀ z : Cx V, cxNativeCotangentCompare V q (cxExtend V J.toLinearMap z) =
        mu * cxNativeCotangentCompare V q z := by
  rw [← cx_dual_type_iff (cxExtend V J.toLinearMap), cx_type_mem_iff, cx_type_mem_iff]
  constructor
  · intro h
    rw [← cx_native_cotangent_intertwines, h, map_smul]
  · intro h
    apply (cxNativeCotangentCompare V).injective
    rw [cx_native_cotangent_intertwines, map_smul]
    exact h

omit [FiniteDimensional ℝ V] in
theorem cx_native_positive_cotangent_pure (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (q : NativeComplexCotangent V) :
    q ∈ cxType (cxNativeCotangentOperator V J) Complex.I ↔
      ∃ f : NativeRealCotangent V, q = (1:ℂ) ⊗ₜ[ℝ] f - Complex.I ⊗ₜ[ℝ] (f.comp J) :=
  cx_positive_kernel_iff (NativeRealCotangent V) (cxNativeRealTranspose V J)
    (cx_native_real_transpose_square V J hJ) q

omit [FiniteDimensional ℝ V] in
theorem cx_native_negative_cotangent_pure (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (q : NativeComplexCotangent V) :
    q ∈ cxType (cxNativeCotangentOperator V J) (-Complex.I) ↔
      ∃ f : NativeRealCotangent V, q = (1:ℂ) ⊗ₜ[ℝ] f + Complex.I ⊗ₜ[ℝ] (f.comp J) :=
  cx_negative_kernel_iff (NativeRealCotangent V) (cxNativeRealTranspose V J)
    (cx_native_real_transpose_square V J hJ) q

/-- Restriction of the canonical evaluation gives the actual single-type
identification of the tensor-extended continuous real dual. -/
def cxNativeCotangentTypeComparison (J : V →L[ℝ] V) (mu : ℂ) :
    cxType (cxNativeCotangentOperator V J) mu ≃ₗ[ℂ]
      cxType (cxDualAction (cxExtend V J.toLinearMap)) mu := by
  let D := cxNativeCotangentCompare V
  let AB := cxDualAction (cxExtend V J.toLinearMap)
  have h (q : NativeComplexCotangent V) :
      q ∈ cxType (cxNativeCotangentOperator V J) mu ↔ D q ∈ cxType AB mu :=
    (cx_native_cotangent_type_iff V J mu q).trans (cx_dual_type_iff _ _ _).symm
  refine { D.toLinearMap.restrict (fun q hq => (h q).mp hq) with
    invFun := fun f => ⟨D.symm (f : TensorDual V), (h _).mpr
      (by rw [D.apply_symm_apply]; exact f.property)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro q
    apply Subtype.ext
    exact D.symm_apply_apply (q : NativeComplexCotangent V)
  · intro f
    apply Subtype.ext
    exact D.apply_symm_apply (f : TensorDual V)

def cxNativeCotangentTypeDual (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (mu : ℂ) (hmu : mu*mu = -1) :
    cxType (cxNativeCotangentOperator V J) mu ≃ₗ[ℂ]
      FiberComplexDual (cxType (cxExtend V J.toLinearMap) mu) :=
  (cxNativeCotangentTypeComparison V J mu).trans
    (cxDualTypeEquiv (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ) mu hmu)

theorem cx_native_cotangent_type_dual_restrict (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (mu : ℂ) (hmu : mu*mu = -1) (q : cxType (cxNativeCotangentOperator V J) mu)
    (v : cxType (cxExtend V J.toLinearMap) mu) :
    cxNativeCotangentTypeDual V J hJ mu hmu q v =
      cxNativeCotangentCompare V (q : NativeComplexCotangent V) (v : Cx V) := rfl

def cxNativeCotangentSplit (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) :
    NativeComplexCotangent V ≃ₗ[ℂ]
      (FiberComplexDual (cxType (cxExtend V J.toLinearMap) Complex.I) ×
        FiberComplexDual (cxType (cxExtend V J.toLinearMap) (-Complex.I))) :=
  (cxNativeCotangentCompare V).trans
    (cxDualRestrictionSplit (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ))

theorem cx_native_cotangent_split_restrict_plus (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (q : NativeComplexCotangent V) (v : cxType (cxExtend V J.toLinearMap) Complex.I) :
    (cxNativeCotangentSplit V J hJ q).1 v = cxNativeCotangentCompare V q (v : Cx V) :=
  cx_dual_split_restrict_positive _ _ _ v

theorem cx_native_cotangent_split_restrict_minus (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (q : NativeComplexCotangent V) (v : cxType (cxExtend V J.toLinearMap) (-Complex.I)) :
    (cxNativeCotangentSplit V J hJ q).2 v = cxNativeCotangentCompare V q (v : Cx V) :=
  cx_dual_split_restrict_negative _ _ _ v

theorem cx_native_cotangent_split_inverse (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v)
    (f : FiberComplexDual (cxType (cxExtend V J.toLinearMap) Complex.I))
    (g : FiberComplexDual (cxType (cxExtend V J.toLinearMap) (-Complex.I))) :
    cxNativeCotangentCompare V ((cxNativeCotangentSplit V J hJ).symm (f,g)) =
      f.comp (cxTypeMap (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ)
        Complex.I Complex.I_mul_I) +
      g.comp (cxTypeMap (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ)
        (-Complex.I) cx_neg_I_mul_neg_I) := by
  change cxNativeCotangentCompare V ((cxNativeCotangentCompare V).symm
    ((cxDualRestrictionSplit (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ)).symm
      (f,g))) = _
  rw [LinearEquiv.apply_symm_apply, cx_dual_split_inverse_add_extensions]

theorem cx_native_cotangent_project_pairing (J : V →L[ℝ] V) (mu : ℂ) (q : NativeComplexCotangent V) :
    cxNativeCotangentCompare V (cxProject (cxNativeCotangentOperator V J) mu q) =
      (cxNativeCotangentCompare V q).comp (cxProject (cxExtend V J.toLinearMap) mu) := by
  rw [cx_project_apply, map_smul, map_sub, map_smul, cx_native_cotangent_intertwines,
    ← cx_project_apply, cx_dual_project_is_precomposition]

#print axioms cxNativeCotangentCompare
#print axioms cx_native_cotangent_pair_tmul
#print axioms cxNativeRealTranspose
#print axioms cx_native_real_transpose_square
#print axioms cx_native_cotangent_intertwines
#print axioms cx_native_cotangent_type_iff
#print axioms cx_native_positive_cotangent_pure
#print axioms cx_native_negative_cotangent_pure
#print axioms cxNativeCotangentTypeComparison
#print axioms cxNativeCotangentTypeDual
#print axioms cx_native_cotangent_type_dual_restrict
#print axioms cxNativeCotangentSplit
#print axioms cx_native_cotangent_split_restrict_plus
#print axioms cx_native_cotangent_split_restrict_minus
#print axioms cx_native_cotangent_split_inverse
#print axioms cx_native_cotangent_project_pairing
end CannasHarness.Chapter14ActualComplexification

import CannasHarness.Chapter14ActualNativeComplexCotangent
import Mathlib.Geometry.Manifold.IsManifold.Basic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 420000
noncomputable section

open scoped TensorProduct Manifold ContDiff
namespace ActualCannasCh14ComplexCotangentRAW
open CannasHarness.Chapter14ActualComplexification

section Native
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/- Literal tangent and continuous real cotangent types; the native tangent
is definitionally its real model as a topological real module. -/
set_option backward.isDefEq.respectTransparency false in
theorem printed_p79_native_literal_tensor_pairing [FiniteDimensional ℝ E] (x : M) :
    let T := TangentSpace 𝓘(ℝ,E) x
    ∃ D : (ℂ ⊗[ℝ] (T →L[ℝ] ℝ)) ≃ₗ[ℂ] ((ℂ ⊗[ℝ] T) →ₗ[ℂ] ℂ),
      ∀ (a b : ℂ) (f : T →L[ℝ] ℝ) (v : T),
        D (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] v) = a*b*(f v : ℂ) := by
  change ∃ D : NativeComplexCotangent E ≃ₗ[ℂ] TensorDual E,
    ∀ (a b : ℂ) (f : E →L[ℝ] ℝ) (v : E), D (a ⊗ₜ[ℝ] f) (b ⊗ₜ[ℝ] v) = a*b*(f v : ℂ)
  exact ⟨cxNativeCotangentCompare E, cx_native_cotangent_pair_tmul E⟩

set_option backward.isDefEq.respectTransparency false in
theorem printed_p79_native_restricts_to_both_actual_tangent_duals [FiniteDimensional ℝ E]
    (x : M) (J : TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x)
    (hJ : ∀ v : TangentSpace 𝓘(ℝ,E) x, J (J v) = -v) :
    let T := TangentSpace 𝓘(ℝ,E) x
    let Z := ℂ ⊗[ℝ] T
    let A : Z →ₗ[ℂ] Z := J.toLinearMap.baseChange ℂ
    let P := (A - Complex.I • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    let N := (A - (-Complex.I) • (LinearMap.id : Z →ₗ[ℂ] Z)).ker
    ∃ D : (ℂ ⊗[ℝ] (T →L[ℝ] ℝ)) ≃ₗ[ℂ] (Z →ₗ[ℂ] ℂ),
      ∃ S : (ℂ ⊗[ℝ] (T →L[ℝ] ℝ)) ≃ₗ[ℂ] ((P →ₗ[ℂ] ℂ) × (N →ₗ[ℂ] ℂ)),
        (∀ (q : ℂ ⊗[ℝ] (T →L[ℝ] ℝ)) (v : P), (S q).1 v = D q (v : Z)) ∧
        (∀ (q : ℂ ⊗[ℝ] (T →L[ℝ] ℝ)) (v : N), (S q).2 v = D q (v : Z)) := by
  let j : E →L[ℝ] E := J
  have hj : ∀ v : E, j (j v) = -v := hJ
  let A := cxExtend E j.toLinearMap
  change ∃ D : NativeComplexCotangent E ≃ₗ[ℂ] TensorDual E,
    ∃ S : NativeComplexCotangent E ≃ₗ[ℂ]
        (FiberComplexDual (cxType A Complex.I) × FiberComplexDual (cxType A (-Complex.I))),
      (∀ (q : NativeComplexCotangent E) (v : cxType A Complex.I), (S q).1 v = D q (v : Cx E)) ∧
      (∀ (q : NativeComplexCotangent E) (v : cxType A (-Complex.I)), (S q).2 v = D q (v : Cx E))
  exact ⟨cxNativeCotangentCompare E, cxNativeCotangentSplit E j hj,
    cx_native_cotangent_split_restrict_plus E j hj, cx_native_cotangent_split_restrict_minus E j hj⟩

end Native

section Formulas

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The original pure descriptions and projections are checked on the
same tensor carrier; the preceding audit literally specializes it to TₓM. -/
theorem printed_p79_native_cotangent_types_have_the_literal_pure_descriptions
    (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (q : ℂ ⊗[ℝ] (V →L[ℝ] ℝ)) :
    let A : Cx V →ₗ[ℂ] Cx V := J.toLinearMap.baseChange ℂ
    let f := cxNativeCotangentCompare V q
    ((∀ z : Cx V, f (A z) = Complex.I * f z) ↔
      ∃ a : V →L[ℝ] ℝ, q = (1:ℂ) ⊗ₜ[ℝ] a - Complex.I ⊗ₜ[ℝ] (a.comp J)) ∧
    ((∀ z : Cx V, f (A z) = (-Complex.I) * f z) ↔
      ∃ a : V →L[ℝ] ℝ, q = (1:ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] (a.comp J)) := by
  exact ⟨(cx_native_cotangent_type_iff V J Complex.I q).symm.trans
      (cx_native_positive_cotangent_pure V J hJ q),
    (cx_native_cotangent_type_iff V J (-Complex.I) q).symm.trans
      (cx_native_negative_cotangent_pure V J hJ q)⟩

theorem printed_p79_native_cotangent_half_projection_values (J : V →L[ℝ] V)
    (q : ℂ ⊗[ℝ] (V →L[ℝ] ℝ)) (z : ℂ ⊗[ℝ] V) :
    let A := J.toLinearMap.baseChange ℂ
    let f := cxNativeCotangentCompare V q
    let B := cxNativeCotangentOperator V J
    cxNativeCotangentCompare V (cxProject B Complex.I q) z =
      (1/2:ℂ) * (f z - Complex.I * f (A z)) ∧
    cxNativeCotangentCompare V (cxProject B (-Complex.I) q) z =
      (1/2:ℂ) * (f z + Complex.I * f (A z)) := by
  have hp := cx_native_cotangent_project_pairing V J Complex.I q
  have hn := cx_native_cotangent_project_pairing V J (-Complex.I) q
  exact ⟨(DFunLike.congr_fun hp z).trans
      (cx_covector_plus_projection_literal (cxExtend V J.toLinearMap) (cxNativeCotangentCompare V q) z),
    (DFunLike.congr_fun hn z).trans
      (cx_covector_minus_projection_literal (cxExtend V J.toLinearMap) (cxNativeCotangentCompare V q) z)⟩

theorem printed_p79_native_type_dual_inverse_is_actual_zero_extension
    (J : V →L[ℝ] V) (hJ : ∀ v : V, J (J v) = -v) (mu : ℂ) (hmu : mu*mu = -1)
    (a : cxType (cxExtend V J.toLinearMap) mu →ₗ[ℂ] ℂ) (z : Cx V) :
    let T := cxNativeCotangentTypeDual V J hJ mu hmu
    cxNativeCotangentCompare V (T.symm a).val z =
      a (cxTypeMap (cxExtend V J.toLinearMap) (cx_extend_square V J.toLinearMap hJ) mu hmu z) := by
  let A := cxExtend V J.toLinearMap
  let U := cxDualTypeEquiv A (cx_extend_square V J.toLinearMap hJ) mu hmu
  let D := cxNativeCotangentCompare V
  have he := D.apply_symm_apply (U.symm a).val
  exact (DFunLike.congr_fun he z).trans
    (cx_dual_type_equiv_extend A (cx_extend_square V J.toLinearMap hJ) mu hmu a z)

end Formulas

#print axioms printed_p79_native_literal_tensor_pairing
#print axioms printed_p79_native_restricts_to_both_actual_tangent_duals
#print axioms printed_p79_native_cotangent_types_have_the_literal_pure_descriptions
#print axioms printed_p79_native_cotangent_half_projection_values
#print axioms printed_p79_native_type_dual_inverse_is_actual_zero_extension
end ActualCannasCh14ComplexCotangentRAW

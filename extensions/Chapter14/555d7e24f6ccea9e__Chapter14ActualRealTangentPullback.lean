import CannasHarness.Chapter14ActualComplexGradePullback

/-!
# Scalar extension of true real tangent maps

The complex-linear map appearing in projection naturality is the actual
scalar extension ℂ⊗L, not a selected complex-linear replacement. It
intertwines the true J operators when the given real map does, and its
cotangent pairing is the actual transpose of L. Genuine real linear
changes of frame give naturality for the transported J.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section

open scoped TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section RealModules
variable {V W U : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup U] [Module ℝ U]
variable {ι : Type*}

abbrev cxAltRealPull (L : V →ₗ[ℝ] W) : ActualAlt ι (Cx W) →ₗ[ℂ] ActualAlt ι (Cx V) :=
  cxAltPull (L.baseChange ℂ)

theorem cx_real_base_change_tmul (L : V →ₗ[ℝ] W) (a : ℂ) (v : V) :
    L.baseChange ℂ (a ⊗ₜ[ℝ] v) = a ⊗ₜ[ℝ] L v := rfl

theorem cx_real_base_change_intertwines (A : V →ₗ[ℝ] V) (B : W →ₗ[ℝ] W) (L : V →ₗ[ℝ] W)
    (h : ∀ v, L (A v) = B (L v)) (z : Cx V) :
    L.baseChange ℂ (cxExtend V A z) = cxExtend W B (L.baseChange ℂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp only [cx_extend_tmul, LinearMap.baseChange_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem cx_alt_real_pull_id :
    cxAltRealPull (ι := ι) (LinearMap.id : V →ₗ[ℝ] V) = LinearMap.id := by
  change cxAltPull (ι := ι) ((LinearMap.id : V →ₗ[ℝ] V).baseChange ℂ) = _
  rw [LinearMap.baseChange_id, cx_alt_pull_id]

theorem cx_alt_real_pull_comp (L : V →ₗ[ℝ] W) (K : W →ₗ[ℝ] U) :
    cxAltRealPull (ι := ι) (K.comp L) = (cxAltRealPull L).comp (cxAltRealPull K) := by
  change cxAltPull (ι := ι) ((K.comp L).baseChange ℂ) = _
  rw [LinearMap.baseChange_comp, cx_alt_pull_comp]

theorem cx_alt_real_pull_tmul (L : V →ₗ[ℝ] W) (w : ActualAlt ι (Cx W))
    (a : ι → ℂ) (v : ι → V) :
    cxAltRealPull L w (fun j => a j ⊗ₜ[ℝ] v j) = w (fun j => a j ⊗ₜ[ℝ] L (v j)) :=
  rfl

end RealModules

section Native
variable (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

def cxRealCotPull (L : V →L[ℝ] W) : NativeRealCotangent W →ₗ[ℝ] NativeRealCotangent V :=
  ContinuousLinearMap.lcomp ℝ L

theorem cx_real_cot_pull_apply (L : V →L[ℝ] W) (f : NativeRealCotangent W) (v : V) :
    cxRealCotPull V W L f v = f (L v) := rfl

def cxTransportJ (L : V ≃L[ℝ] W) (JV : V →L[ℝ] V) : W →L[ℝ] W :=
  L.toContinuousLinearMap.comp (JV.comp L.symm.toContinuousLinearMap)

theorem cx_transport_J_intertwines (L : V ≃L[ℝ] W) (JV : V →L[ℝ] V) (v : V) :
    L (JV v) = cxTransportJ V W L JV (L v) := by
  change L (JV v) = L (JV (L.symm (L v)))
  rw [L.symm_apply_apply]

theorem cx_transport_J_square (L : V ≃L[ℝ] W) (JV : V →L[ℝ] V) (hJV : ∀ z, JV (JV z) = -z)
    (w : W) : cxTransportJ V W L JV (cxTransportJ V W L JV w) = -w := by
  change L (JV (L.symm (L (JV (L.symm w))))) = -w
  rw [L.symm_apply_apply, hJV, map_neg, L.apply_symm_apply]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

theorem cx_native_cot_pull_pair (L : V →L[ℝ] W) (q : NativeComplexCotangent W) :
    cxNativeCotangentCompare V ((cxRealCotPull V W L).baseChange ℂ q) =
      (cxNativeCotangentCompare W q).comp (L.toLinearMap.baseChange ℂ) := by
  induction q using TensorProduct.induction_on with
  | zero => simp
  | tmul a f =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro b v
    change cxNativeCotangentCompare V ((cxRealCotPull V W L).baseChange ℂ (a ⊗ₜ[ℝ] f))
        (b ⊗ₜ[ℝ] v) =
      cxNativeCotangentCompare W (a ⊗ₜ[ℝ] f) (L.toLinearMap.baseChange ℂ (b ⊗ₜ[ℝ] v))
    rw [LinearMap.baseChange_tmul, cx_native_cotangent_pair_tmul, LinearMap.baseChange_tmul,
      cx_native_cotangent_pair_tmul, cx_real_cot_pull_apply]
    rfl
  | add u v hu hv =>
    simp only [map_add, hu, hv, LinearMap.add_comp]

theorem cx_native_real_tangent_projection_natural
    (JV : V →L[ℝ] V) (hJV : ∀ z, JV (JV z) = -z)
    (JW : W →L[ℝ] W) (hJW : ∀ z, JW (JW z) = -z)
    (L : V →L[ℝ] W) (hL : ∀ z, L (JV z) = JW (L z)) {k : ℕ} (p : Fin (k+1)) :
    (cxNativeTypeProjection V JV hJV p).comp (cxAltRealPull L.toLinearMap) =
      (cxAltRealPull L.toLinearMap).comp (cxNativeTypeProjection W JW hJW p) :=
  cx_native_type_projection_natural V JV hJV W JW hJW (L.toLinearMap.baseChange ℂ)
    (cx_real_base_change_intertwines JV.toLinearMap JW.toLinearMap L.toLinearMap hL) p

theorem cx_transported_J_projection_natural
    (JV : V →L[ℝ] V) (hJV : ∀ z, JV (JV z) = -z)
    (L : V ≃L[ℝ] W) {k : ℕ} (p : Fin (k+1)) :
    (cxNativeTypeProjection V JV hJV p).comp (cxAltRealPull L.toLinearEquiv.toLinearMap) =
      (cxAltRealPull L.toLinearEquiv.toLinearMap).comp
        (cxNativeTypeProjection W (cxTransportJ V W L JV) (cx_transport_J_square V W L JV hJV) p) :=
  cx_native_real_tangent_projection_natural V W JV hJV (cxTransportJ V W L JV)
    (cx_transport_J_square V W L JV hJV) L.toContinuousLinearMap
    (cx_transport_J_intertwines V W L JV) p

end Native

#print axioms cx_real_base_change_tmul
#print axioms cx_real_base_change_intertwines
#print axioms cx_alt_real_pull_id
#print axioms cx_alt_real_pull_comp
#print axioms cx_alt_real_pull_tmul
#print axioms cxRealCotPull
#print axioms cx_real_cot_pull_apply
#print axioms cxTransportJ
#print axioms cx_transport_J_intertwines
#print axioms cx_transport_J_square
#print axioms cx_native_cot_pull_pair
#print axioms cx_native_real_tangent_projection_natural
#print axioms cx_transported_J_projection_natural

end CannasHarness.Chapter14ActualComplexification

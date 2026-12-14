import CannasHarness.Chapter15ActualOpenTypedExteriorNaturality
import CannasHarness.Chapter14ActualNativeDolbeaultKernelImage

/-! Genuine restriction on the literal (p,0) Dolbeault kernel for
every finite p. The base maps are the actual inherited open inclusions,
and the true native bar-partial intertwines the restrictions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1470000
noncomputable section

open ChartedSpace TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_dolbeault_to_open_p_zero (p : ℕ) (U : Opens M)
    (w : cxActualNativeSmoothBidegree E M p 0) :
    cxActualNativeDolbeaultDifferential E U p 0
        (cxActualNativeTypeToOpen E M (cxActualNativeBidegreePositive p 0) U w) =
      cxActualNativeTypeToOpen E M (cxActualNativeBidegreePositive p 1) U
        (cxActualNativeDolbeaultDifferential E M p 0 w) :=
  cx_actual_native_bar_partial_to_open E M U w

theorem cx_actual_native_dolbeault_open_restrict_p_zero (p : ℕ) {U V : Opens M} (hUV : U ≤ V)
    (w : cxActualNativeSmoothBidegree E V p 0) :
    cxActualNativeDolbeaultDifferential E U p 0
        (cxActualNativeTypeOpenRestrict E M (cxActualNativeBidegreePositive p 0) hUV w) =
      cxActualNativeTypeOpenRestrict E M (cxActualNativeBidegreePositive p 1) hUV
        (cxActualNativeDolbeaultDifferential E V p 0 w) :=
  cx_actual_native_bar_partial_open_restrict E M hUV w

abbrev cxActualNativeHolomorphicPSections (p : ℕ) :=
  cxActualNativeDolbeaultCycles E M p 0

def cxActualNativeHolomorphicPToOpen (p : ℕ) (U : Opens M) :
    cxActualNativeHolomorphicPSections E M p →ₗ[ℂ] cxActualNativeHolomorphicPSections E U p where
  toFun u := ⟨cxActualNativeTypeToOpen E M (cxActualNativeBidegreePositive p 0) U u.val, by
    have h : cxActualNativeDolbeaultDifferential E M p 0 u.val = 0 := u.property
    change cxActualNativeDolbeaultDifferential E U p 0
      (cxActualNativeTypeToOpen E M (cxActualNativeBidegreePositive p 0) U u.val) = 0
    rw [cx_actual_native_dolbeault_to_open_p_zero E M p U u.val,h,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

def cxActualNativeHolomorphicPOpenRestrict (p : ℕ) {U V : Opens M} (hUV : U ≤ V) :
    cxActualNativeHolomorphicPSections E V p →ₗ[ℂ] cxActualNativeHolomorphicPSections E U p where
  toFun u := ⟨cxActualNativeTypeOpenRestrict E M (cxActualNativeBidegreePositive p 0) hUV u.val, by
    have h : cxActualNativeDolbeaultDifferential E V p 0 u.val = 0 := u.property
    change cxActualNativeDolbeaultDifferential E U p 0
      (cxActualNativeTypeOpenRestrict E M (cxActualNativeBidegreePositive p 0) hUV u.val) = 0
    rw [cx_actual_native_dolbeault_open_restrict_p_zero E M p hUV u.val,h,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem cx_actual_native_holomorphic_p_to_open_value (p : ℕ) (U : Opens M)
    (u : cxActualNativeHolomorphicPSections E M p) (x : U) :
    (cxActualNativeHolomorphicPToOpen E M p U u).val.val x = u.val.val x.val := rfl

theorem cx_actual_native_holomorphic_p_open_restrict_value (p : ℕ) {U V : Opens M} (hUV : U ≤ V)
    (u : cxActualNativeHolomorphicPSections E V p) (x : U) :
    (cxActualNativeHolomorphicPOpenRestrict E M p hUV u).val.val x =
      u.val.val (Opens.inclusion hUV x) := rfl

theorem cx_actual_native_holomorphic_p_open_restrict_id (p : ℕ) (U : Opens M) :
    cxActualNativeHolomorphicPOpenRestrict E M p (le_refl U) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (Subtype.ext rfl)

theorem cx_actual_native_holomorphic_p_open_restrict_comp (p : ℕ) {U V W : Opens M}
    (hUV : U ≤ V) (hVW : V ≤ W) :
    (cxActualNativeHolomorphicPOpenRestrict E M p hUV).comp
      (cxActualNativeHolomorphicPOpenRestrict E M p hVW) =
      cxActualNativeHolomorphicPOpenRestrict E M p (hUV.trans hVW) := by
  apply LinearMap.ext
  intro u
  exact Subtype.ext (Subtype.ext rfl)

end

#print axioms cx_actual_native_dolbeault_to_open_p_zero
#print axioms cx_actual_native_dolbeault_open_restrict_p_zero
#print axioms cxActualNativeHolomorphicPToOpen
#print axioms cxActualNativeHolomorphicPOpenRestrict
#print axioms cx_actual_native_holomorphic_p_to_open_value
#print axioms cx_actual_native_holomorphic_p_open_restrict_value
#print axioms cx_actual_native_holomorphic_p_open_restrict_id
#print axioms cx_actual_native_holomorphic_p_open_restrict_comp

end CannasHarness.Chapter14ActualComplexification

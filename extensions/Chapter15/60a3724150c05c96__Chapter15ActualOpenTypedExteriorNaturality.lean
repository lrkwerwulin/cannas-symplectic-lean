import CannasHarness.Chapter15ActualOpenExteriorNaturality
import CannasHarness.Chapter15ActualHolomorphicOneOpenSheafAxioms
import CannasHarness.Chapter14ActualNativeTypedExteriorLinear

/-! The literal inherited complex structure has the same pointwise J.
Bringing its actual native type projectors past restriction gives the
two true typed exterior operators, in every finite degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1440000
noncomputable section

open Set ChartedSpace TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ} {r : ℕ∞ω}

omit [FiniteDimensional ℝ E] in
theorem cx_open_relative_intrinsic_J_eq {U V : Opens M} (hUV : U ≤ V) (x : U) :
    (cxInducedComplexAtlasJ E U x : E →L[ℝ] E) =
      (cxInducedComplexAtlasJ E V (Opens.inclusion hUV x) : E →L[ℝ] E) := by
  apply ContinuousLinearMap.ext
  intro u
  have h := cx_actual_holomorphic_mfderiv_commutes_native_J E U E V
    (Opens.inclusion hUV : U → V) (contMDiff_inclusion hUV) x u
  rw [cx_open_relative_native_mfderiv_id E M hUV x] at h
  exact h

def cxActualNativeTypeToOpen (p : Fin (k+1)) (U : Opens M) :
    cxNativeCoeffTypeSections E M r k p →ₗ[ℂ] cxNativeCoeffTypeSections E U r k p where
  toFun w := ⟨fun x => w.val x.val,
    ⟨cx_open_subtype_native_coeff_regular E M U w.val w.property.1, fun x => by
      change w.val x.val ∈ cxNativeExactGrade E (cxInducedComplexAtlasJ E U x : E →L[ℝ] E) p
      rw [cx_open_subtype_intrinsic_J_eq E M U x]
      exact w.property.2 x.val⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def cxActualNativeTypeOpenRestrict (p : Fin (k+1)) {U V : Opens M} (hUV : U ≤ V) :
    cxNativeCoeffTypeSections E V r k p →ₗ[ℂ] cxNativeCoeffTypeSections E U r k p where
  toFun w := ⟨fun x => w.val (Opens.inclusion hUV x),
    ⟨cx_open_relative_native_coeff_regular E M hUV w.val w.property.1, fun x => by
      change w.val (Opens.inclusion hUV x) ∈
        cxNativeExactGrade E (cxInducedComplexAtlasJ E U x : E →L[ℝ] E) p
      rw [cx_open_relative_intrinsic_J_eq E M hUV x]
      exact w.property.2 (Opens.inclusion hUV x)⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
private theorem cx_actual_projector_congr_J {J K : E →L[ℝ] E}
    (hJ : ∀ u, J (J u) = -u) (hK : ∀ u, K (K u) = -u) (h : J = K)
    (p : Fin (k+1)) (w : ActualAlt (Fin k) (Cx E)) :
    cxNativeTypeProjection E J hJ p w = cxNativeTypeProjection E K hK p w := by
  subst K
  rfl

theorem cx_actual_native_projection_to_open (p : Fin (k+1)) (U : Opens M)
    (w : cxNativeCoeffSections E M r k) :
    cxNativeCoeffTypeProjection E U p (cxActualNativeCoeffToOpen E M U w) =
      cxActualNativeTypeToOpen E M p U (cxNativeCoeffTypeProjection E M p w) := by
  apply Subtype.ext
  funext x
  exact cx_actual_projector_congr_J E
    (cx_induced_complex_atlas_J_square E U x) (cx_induced_complex_atlas_J_square E M x.val)
    (cx_open_subtype_intrinsic_J_eq E M U x) p (w.val x.val)

theorem cx_actual_native_projection_open_restrict (p : Fin (k+1)) {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeCoeffSections E V r k) :
    cxNativeCoeffTypeProjection E U p (cxActualNativeCoeffOpenRestrict E M hUV w) =
      cxActualNativeTypeOpenRestrict E M p hUV (cxNativeCoeffTypeProjection E V p w) := by
  apply Subtype.ext
  funext x
  exact cx_actual_projector_congr_J E
    (cx_induced_complex_atlas_J_square E U x)
    (cx_induced_complex_atlas_J_square E V (Opens.inclusion hUV x))
    (cx_open_relative_intrinsic_J_eq E M hUV x) p (w.val (Opens.inclusion hUV x))

variable {p : Fin (k+1)}

theorem cx_actual_native_projected_d_to_open (s : Fin (k+2)) (U : Opens M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeTypedExteriorProjection E U s (cxActualNativeTypeToOpen E M p U w) =
      cxActualNativeTypeToOpen E M s U (cxActualNativeTypedExteriorProjection E M s w) := by
  let v : cxNativeCoeffSections E M ∞ k := ⟨w.val,w.property.1⟩
  change cxNativeCoeffTypeProjection E U s
      (cxActualNativeSmoothExterior E U (cxActualNativeCoeffToOpen E M U v)) =
    cxActualNativeTypeToOpen E M s U (cxNativeCoeffTypeProjection E M s (cxActualNativeSmoothExterior E M v))
  rw [cx_actual_native_d_to_open E M U v,cx_actual_native_projection_to_open]

theorem cx_actual_native_projected_d_open_restrict (s : Fin (k+2)) {U V : Opens M}
    (hUV : U ≤ V) (w : cxNativeCoeffTypeSections E V ∞ k p) :
    cxActualNativeTypedExteriorProjection E U s (cxActualNativeTypeOpenRestrict E M p hUV w) =
      cxActualNativeTypeOpenRestrict E M s hUV (cxActualNativeTypedExteriorProjection E V s w) := by
  let v : cxNativeCoeffSections E V ∞ k := ⟨w.val,w.property.1⟩
  change cxNativeCoeffTypeProjection E U s
      (cxActualNativeSmoothExterior E U (cxActualNativeCoeffOpenRestrict E M hUV v)) =
    cxActualNativeTypeOpenRestrict E M s hUV (cxNativeCoeffTypeProjection E V s (cxActualNativeSmoothExterior E V v))
  rw [cx_actual_native_d_open_restrict E M hUV v,cx_actual_native_projection_open_restrict]

theorem cx_actual_native_partial_to_open (U : Opens M) (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativePartial E U (cxActualNativeTypeToOpen E M p U w) =
      cxActualNativeTypeToOpen E M p.succ U (cxActualNativePartial E M w) :=
  cx_actual_native_projected_d_to_open E M p.succ U w

theorem cx_actual_native_bar_partial_to_open (U : Opens M)
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativeBarPartial E U (cxActualNativeTypeToOpen E M p U w) =
      cxActualNativeTypeToOpen E M p.castSucc U (cxActualNativeBarPartial E M w) :=
  cx_actual_native_projected_d_to_open E M p.castSucc U w

theorem cx_actual_native_partial_open_restrict {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeCoeffTypeSections E V ∞ k p) :
    cxActualNativePartial E U (cxActualNativeTypeOpenRestrict E M p hUV w) =
      cxActualNativeTypeOpenRestrict E M p.succ hUV (cxActualNativePartial E V w) :=
  cx_actual_native_projected_d_open_restrict E M p.succ hUV w

theorem cx_actual_native_bar_partial_open_restrict {U V : Opens M} (hUV : U ≤ V)
    (w : cxNativeCoeffTypeSections E V ∞ k p) :
    cxActualNativeBarPartial E U (cxActualNativeTypeOpenRestrict E M p hUV w) =
      cxActualNativeTypeOpenRestrict E M p.castSucc hUV (cxActualNativeBarPartial E V w) :=
  cx_actual_native_projected_d_open_restrict E M p.castSucc hUV w

end

#print axioms cx_open_relative_intrinsic_J_eq
#print axioms cxActualNativeTypeToOpen
#print axioms cxActualNativeTypeOpenRestrict
#print axioms cx_actual_native_projection_to_open
#print axioms cx_actual_native_projection_open_restrict
#print axioms cx_actual_native_projected_d_to_open
#print axioms cx_actual_native_projected_d_open_restrict
#print axioms cx_actual_native_partial_to_open
#print axioms cx_actual_native_bar_partial_to_open
#print axioms cx_actual_native_partial_open_restrict
#print axioms cx_actual_native_bar_partial_open_restrict

end CannasHarness.Chapter14ActualComplexification

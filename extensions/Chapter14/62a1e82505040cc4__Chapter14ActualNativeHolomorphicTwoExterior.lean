import CannasHarness.Chapter14ActualNativeTwoExteriorCrossChart
import CannasHarness.Chapter14ActualNativeSmoothThreePullback
import CannasHarness.Chapter14ActualNativeHolomorphicTwoProjections

/-! Cannas's true holomorphic pullback/exterior identities on arbitrary
native two-forms and their three input types. The output is the same
smooth pullback on arbitrary genuine three-forms. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1540000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Exterior
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

theorem cx_actual_native_three_intrinsic_projection_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (r : Fin 4) (w : cxNativeAltField F N 3) :
    cxActualAtlasFieldProjection E M r (cxNativeFieldPull E M F N g w) =
      cxNativeFieldPull E M F N g (cxActualAtlasFieldProjection F N r w) :=
  cx_native_field_projection_natural E M F N
    (cxInducedComplexAtlasJ E M) (cxInducedComplexAtlasJ F N)
    (cx_induced_complex_atlas_J_square E M) (cx_induced_complex_atlas_J_square F N)
    g (cx_actual_holomorphic_mfderiv_commutes_native_J E M F N g hg) r w

theorem cx_actual_native_three_pull_preserves_grade (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (r : Fin 4) (w : cxNativeCoeffTypeSections F N ∞ 3 r) (x : M) :
    cxNativeFieldPull E M F N g w.val x ∈
      cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) r := by
  have hF : cxActualAtlasFieldProjection F N r w.val = w.val := by
    funext y
    exact (cx_actual_type_projection_eq_self_iff F (cxInducedComplexAtlasJ F N y)
      (cx_induced_complex_atlas_J_square F N y) r (w.val y)).mpr (w.property.2 y)
  have H := cx_actual_native_three_intrinsic_projection_pullback E M F N g hg r w.val
  rw [hF] at H
  exact (cx_actual_type_projection_eq_self_iff E (cxInducedComplexAtlasJ E M x)
    (cx_induced_complex_atlas_J_square E M x) r (cxNativeFieldPull E M F N g w.val x)).mp
      (congrFun H x)

def cxActualNativePullbackThreeType (g : M → N) (hg : ContMDiff IC JC ∞ g) (r : Fin 4) :
    cxNativeCoeffTypeSections F N ∞ 3 r →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ 3 r where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val,
    ⟨cx_actual_native_smooth_three_pullback E M F N g hg ⟨w.val,w.property.1⟩,
      cx_actual_native_three_pull_preserves_grade E M F N g hg r w⟩⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

theorem cx_actual_native_three_typed_projection_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (r : Fin 4) (w : cxNativeCoeffSections F N ∞ 3) :
    cxNativeCoeffTypeProjection E M r (cxActualNativePullbackThree E M F N g hg w) =
      cxActualNativePullbackThreeType E M F N g hg r (cxNativeCoeffTypeProjection F N r w) :=
  Subtype.ext (cx_actual_native_three_intrinsic_projection_pullback E M F N g hg r w.val)

theorem cx_actual_native_d_two_pullback_three_bundled (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 2) :
    cxActualNativeSmoothExterior E M (cxActualNativePullbackTwo E M F N g hg w) =
      cxActualNativePullbackThree E M F N g hg (cxActualNativeSmoothExterior F N w) :=
  Subtype.ext (cx_actual_native_d_two_holomorphic_pullback E M F N g hg w)

theorem cx_actual_native_d_two_projection_pullback_three_bundled (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin 3) (r : Fin 4)
    (w : cxNativeCoeffTypeSections F N ∞ 2 p) :
    cxActualNativeTypedExteriorProjection E M r (cxActualNativePullbackTwoType E M F N g hg p w) =
      cxActualNativePullbackThreeType E M F N g hg r
        (cxActualNativeTypedExteriorProjection F N r w) := by
  let u : cxNativeCoeffSections F N ∞ 2 := ⟨w.val, w.property.1⟩
  let P := cxActualNativeSmoothExterior E M (cxActualNativePullbackTwo E M F N g hg u)
  let Q := cxActualNativeSmoothExterior F N u
  apply Subtype.ext
  change cxActualAtlasFieldProjection E M r P.val =
    cxNativeFieldPull E M F N g (cxActualAtlasFieldProjection F N r Q.val)
  have H : P.val = cxNativeFieldPull E M F N g Q.val :=
    cx_actual_native_d_two_holomorphic_pullback E M F N g hg u
  rw [H]
  exact cx_actual_native_three_intrinsic_projection_pullback E M F N g hg r Q.val

theorem cx_actual_native_d_two_typed_pullback_three_bundled (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (p : Fin 3) (w : cxNativeCoeffTypeSections F N ∞ 2 p) :
    cxActualNativePartial E M (cxActualNativePullbackTwoType E M F N g hg p w) =
      cxActualNativePullbackThreeType E M F N g hg p.succ (cxActualNativePartial F N w) ∧
    cxActualNativeBarPartial E M (cxActualNativePullbackTwoType E M F N g hg p w) =
      cxActualNativePullbackThreeType E M F N g hg p.castSucc (cxActualNativeBarPartial F N w) :=
  ⟨cx_actual_native_d_two_projection_pullback_three_bundled E M F N g hg p p.succ w,
   cx_actual_native_d_two_projection_pullback_three_bundled E M F N g hg p p.castSucc w⟩

end Exterior

#print axioms cx_actual_native_three_intrinsic_projection_pullback
#print axioms cx_actual_native_three_pull_preserves_grade
#print axioms cxActualNativePullbackThreeType
#print axioms cx_actual_native_three_typed_projection_pullback
#print axioms cx_actual_native_d_two_pullback_three_bundled
#print axioms cx_actual_native_d_two_projection_pullback_three_bundled
#print axioms cx_actual_native_d_two_typed_pullback_three_bundled

end CannasHarness.Chapter14ActualComplexification

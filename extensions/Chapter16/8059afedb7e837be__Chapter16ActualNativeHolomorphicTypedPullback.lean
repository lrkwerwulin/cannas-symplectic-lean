import CannasHarness.Chapter16ActualNativeHolomorphicSmoothPullback
import CannasHarness.Chapter14ActualNativeHolomorphicOneProjections

/-!
# All actual native bidegree projections under holomorphic pullback

The genuine smooth finite-degree map preserves each literal native
type submodule, using the true complex-linear manifold differential.
These are complex-linear maps between the native smooth carriers.
The actual typed inclusion of spaces and projection commute with
pullback; identity and composition hold. No exterior covariance here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1340000
noncomputable section

open ChartedSpace Module Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section Grade
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

variable {k : ℕ}

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

theorem cx_actual_native_finite_intrinsic_projection_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) (w : cxNativeAltField F N k) :
    cxActualAtlasFieldProjection E M p (cxNativeFieldPull E M F N g w) =
      cxNativeFieldPull E M F N g (cxActualAtlasFieldProjection F N p w) :=
  cx_native_field_projection_natural E M F N
    (cxInducedComplexAtlasJ E M) (cxInducedComplexAtlasJ F N)
    (cx_induced_complex_atlas_J_square E M) (cx_induced_complex_atlas_J_square F N)
    g (cx_actual_holomorphic_mfderiv_commutes_native_J E M F N g hg) p w

theorem cx_actual_native_finite_pull_preserves_grade (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (p : Fin (k+1)) (w : cxNativeCoeffTypeSections F N ∞ k p) (x : M) :
    cxNativeFieldPull E M F N g w.val x ∈
      cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) p := by
  have hF : cxActualAtlasFieldProjection F N p w.val = w.val := by
    funext y
    exact (cx_actual_type_projection_eq_self_iff F (cxInducedComplexAtlasJ F N y)
      (cx_induced_complex_atlas_J_square F N y) p (w.val y)).mpr (w.property.2 y)
  have H := cx_actual_native_finite_intrinsic_projection_pullback E M F N g hg p w.val
  rw [hF] at H
  exact (cx_actual_type_projection_eq_self_iff E (cxInducedComplexAtlasJ E M x)
    (cx_induced_complex_atlas_J_square E M x) p (cxNativeFieldPull E M F N g w.val x)).mp
      (congrFun H x)

def cxActualNativePullbackSmoothType (g : M → N) (hg : ContMDiff IC JC ∞ g) (p : Fin (k+1)) :
    cxNativeCoeffTypeSections F N ∞ k p →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ k p where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val,
    ⟨cx_actual_native_smooth_finite_pullback E M F N g hg ⟨w.val,w.property.1⟩,
      cx_actual_native_finite_pull_preserves_grade E M F N g hg p w⟩⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

theorem cx_actual_native_finite_typed_projection_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (p : Fin (k+1)) (w : cxNativeCoeffSections F N ∞ k) :
    cxNativeCoeffTypeProjection E M p (cxActualNativePullbackSmooth E M F N g hg w) =
      cxActualNativePullbackSmoothType E M F N g hg p (cxNativeCoeffTypeProjection F N p w) :=
  Subtype.ext (cx_actual_native_finite_intrinsic_projection_pullback E M F N g hg p w.val)


theorem cx_actual_native_smooth_pullback_id (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativePullbackSmooth E M E M id contMDiff_id w = w :=
  Subtype.ext (cx_native_field_pull_id E M w.val)

theorem cx_actual_native_typed_pullback_id (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativePullbackSmoothType E M E M id contMDiff_id p w = w :=
  Subtype.ext (cx_native_field_pull_id E M w.val)

variable (G P : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
    [IsScalarTower ℝ ℂ G] [FiniteDimensional ℝ G] [TopologicalSpace P] [ChartedSpace G P]
    [IsManifold 𝓘(ℂ,G) ∞ P]

theorem cx_actual_native_smooth_pullback_comp (f : M → N) (hf : ContMDiff IC JC ∞ f)
    (g : N → P) (hg : ContMDiff JC 𝓘(ℂ,G) ∞ g)
    (w : cxNativeCoeffSections G P ∞ k) :
    cxActualNativePullbackSmooth E M G P (g ∘ f) (hg.comp hf) w =
      cxActualNativePullbackSmooth E M F N f hf (cxActualNativePullbackSmooth F N G P g hg w) :=
  Subtype.ext (cx_native_field_pull_comp E M F N G P f g
    (cx_actual_holomorphic_map_real_mdifferentiable E M F N f hf)
    (cx_actual_holomorphic_map_real_mdifferentiable F N G P g hg) w.val)

theorem cx_actual_native_typed_pullback_comp (f : M → N) (hf : ContMDiff IC JC ∞ f)
    (g : N → P) (hg : ContMDiff JC 𝓘(ℂ,G) ∞ g) (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections G P ∞ k p) :
    cxActualNativePullbackSmoothType E M G P (g ∘ f) (hg.comp hf) p w =
      cxActualNativePullbackSmoothType E M F N f hf p
        (cxActualNativePullbackSmoothType F N G P g hg p w) :=
  Subtype.ext (cx_native_field_pull_comp E M F N G P f g
    (cx_actual_holomorphic_map_real_mdifferentiable E M F N f hf)
    (cx_actual_holomorphic_map_real_mdifferentiable F N G P g hg) w.val)

end Grade

#print axioms cx_actual_native_finite_intrinsic_projection_pullback
#print axioms cx_actual_native_finite_pull_preserves_grade
#print axioms cxActualNativePullbackSmoothType
#print axioms cx_actual_native_finite_typed_projection_pullback
#print axioms cx_actual_native_smooth_pullback_id
#print axioms cx_actual_native_typed_pullback_id
#print axioms cx_actual_native_smooth_pullback_comp
#print axioms cx_actual_native_typed_pullback_comp

end CannasHarness.Chapter14ActualComplexification

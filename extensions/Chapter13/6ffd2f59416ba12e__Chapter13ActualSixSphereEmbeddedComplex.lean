import CannasHarness.Chapter13ActualG2CrossProduct
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cannas §13.3, actual embedded S⁶ tangent complex structure

The fibers below are the kernels of the actual Fréchet derivative of the defining
norm-square function of the literal round unit sphere. The construction is smooth
as an ambient extension and genuinely maps each embedded tangent fiber to itself.
A comparison with the S⁶ Mathlib manifold charts is not assumed or asserted here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Function
namespace CannasHarness.Chapter13ActualSixSphere

abbrev ActualS6 := Metric.sphere (0 : E7) 1

private def actualE7Diag : E7 →L[ℝ] E7 × E7 :=
  (ContinuousLinearMap.id ℝ E7).prod (ContinuousLinearMap.id ℝ E7)

/-- A genuine native derivative of the norm-squared defining function. -/
theorem actual_seven_norm_sq_hasFDerivAt (x : E7) :
    HasFDerivAt (fun y : E7 => ‖y‖^2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E7)).hasFDerivAt (x,x)
  have hp := h.comp (f := (actualE7Diag : E7 → E7 × E7)) x actualE7Diag.hasFDerivAt
  have hf : ((fun p : E7 × E7 => ⟪p.1,p.2⟫) ∘ (actualE7Diag : E7 → E7 × E7)) =
      (fun y : E7 => ‖y‖^2) := by
    funext y
    exact real_inner_self_eq_norm_sq y
  have hD : ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E7)).deriv (x,x)).comp
      actualE7Diag = (2 : ℝ) • innerSL ℝ x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply, actualE7Diag,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm y x]
    ring
  rw [hf, hD] at hp
  exact hp

theorem actual_seven_norm_sq_smooth :
    ContDiff ℝ ∞ (fun x : E7 => ‖x‖^2) := by
  have h := (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E7)).contDiff (n := ∞)
  have hc := h.comp actualE7Diag.contDiff
  convert hc using 1
  funext x
  exact (real_inner_self_eq_norm_sq x).symm

theorem actual_six_sphere_norm (p : ActualS6) : ‖(p : E7)‖ = 1 := by
  have hp := p.property
  simp only [Metric.mem_sphere, dist_zero_right] at hp
  exact hp

theorem actual_six_sphere_inner_self (p : ActualS6) : ⟪(p : E7),(p : E7)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, actual_six_sphere_norm, one_pow]

abbrev actualSevenLevelDeriv (x : E7) : E7 →L[ℝ] ℝ :=
  fderiv ℝ (fun y : E7 => ‖y‖^2) x

theorem actual_seven_level_deriv_apply (x y : E7) :
    actualSevenLevelDeriv x y = (2 : ℝ) * ⟪x,y⟫ := by
  change fderiv ℝ (fun z : E7 => ‖z‖^2) x y = _
  rw [(actual_seven_norm_sq_hasFDerivAt x).fderiv, smul_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- Every point of the actual unit level is regular, with a literal radial right inverse. -/
theorem actual_six_sphere_level_deriv_radial (p : ActualS6) (a : ℝ) :
    actualSevenLevelDeriv (p : E7) ((a/2) • (p : E7)) = a := by
  rw [actual_seven_level_deriv_apply, real_inner_smul_right, actual_six_sphere_inner_self]
  ring

theorem actual_six_sphere_level_deriv_surjective (p : ActualS6) :
    Surjective (actualSevenLevelDeriv (p : E7)) :=
  fun a => ⟨(a/2) • (p : E7), actual_six_sphere_level_deriv_radial p a⟩

/-- The actual embedded regular-level tangent, not an arbitrary codimension-one fiber. -/
def actualS6EmbeddedTangent (p : ActualS6) : Submodule ℝ E7 :=
  (actualSevenLevelDeriv (p : E7)).toLinearMap.ker

theorem actual_six_sphere_tangent_iff (p : ActualS6) (v : E7) :
    v ∈ actualS6EmbeddedTangent p ↔ ⟪(p : E7),v⟫ = 0 := by
  change actualSevenLevelDeriv (p : E7) v = 0 ↔ _
  rw [actual_seven_level_deriv_apply, mul_eq_zero]
  norm_num

theorem actual_six_sphere_tangent_rank (p : ActualS6) :
    Module.finrank ℝ (actualS6EmbeddedTangent p) = 6 := by
  let D := (actualSevenLevelDeriv (p : E7)).toLinearMap
  have h : Module.finrank ℝ D.range + Module.finrank ℝ D.ker = Module.finrank ℝ E7 :=
    LinearMap.finrank_range_add_finrank_ker D
  have htop : D.range = ⊤ :=
    LinearMap.range_eq_top.mpr (actual_six_sphere_level_deriv_surjective p)
  rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ D.ker = 6
  omega

theorem actual_six_sphere_cross_is_tangent (p : ActualS6) (v : E7) :
    actualCrossSeven (p : E7) v ∈ actualS6EmbeddedTangent p :=
  (actual_six_sphere_tangent_iff p _).mpr (actual_cross_seven_left_orthogonal (p : E7) v)

/-- The genuine restricted operator, with no choice of a tangent frame. -/
def actualS6EmbeddedJ (p : ActualS6) :
    actualS6EmbeddedTangent p →L[ℝ] actualS6EmbeddedTangent p :=
  ((actualCrossSevenLeft (p : E7)).domRestrict (actualS6EmbeddedTangent p)).codRestrict
    (actualS6EmbeddedTangent p) (fun v => actual_six_sphere_cross_is_tangent p ↑v)

theorem actual_six_sphere_embedded_J_apply (p : ActualS6) (v : actualS6EmbeddedTangent p) :
    ((actualS6EmbeddedJ p v : actualS6EmbeddedTangent p) : E7) =
      actualCrossSeven (p : E7) (v : E7) := rfl

theorem actual_six_sphere_embedded_J_sq (p : ActualS6) (v : actualS6EmbeddedTangent p) :
    actualS6EmbeddedJ p (actualS6EmbeddedJ p v) = -v := by
  apply Subtype.ext
  change actualCrossSeven (p : E7) (actualCrossSeven (p : E7) (v : E7)) = -(v : E7)
  rw [actual_cross_seven_double, (actual_six_sphere_tangent_iff p _).mp v.property,
    actual_six_sphere_inner_self, zero_smul, one_smul, zero_sub]

theorem actual_six_sphere_embedded_J_isometry (p : ActualS6)
    (u v : actualS6EmbeddedTangent p) :
    ⟪(actualS6EmbeddedJ p u : E7),(actualS6EmbeddedJ p v : E7)⟫ = ⟪(u : E7),(v : E7)⟫ := by
  have hs := congrArg (fun w : actualS6EmbeddedTangent p => (w : E7))
    (actual_six_sphere_embedded_J_sq p v)
  change actualCrossSeven (p : E7) (actualCrossSeven (p : E7) (v : E7)) = -(v : E7) at hs
  change ⟪actualCrossSeven (p : E7) (u : E7),actualCrossSeven (p : E7) (v : E7)⟫ = _
  rw [actual_cross_seven_skew, hs, inner_neg_right, neg_neg]

/-- Smooth map on the actual ambient product, preserving the sphere's embedded tangent set. -/
theorem actual_six_sphere_embedded_extension_smooth :
    ContDiff ℝ ∞ (fun q : E7 × E7 => (q.1, actualCrossSeven q.1 q.2)) :=
  contDiff_fst.prodMk actual_cross_seven_pair_smooth

#print axioms actual_seven_norm_sq_hasFDerivAt
#print axioms actual_seven_norm_sq_smooth
#print axioms actual_six_sphere_norm
#print axioms actual_six_sphere_level_deriv_radial
#print axioms actual_six_sphere_level_deriv_surjective
#print axioms actualS6EmbeddedTangent
#print axioms actual_six_sphere_tangent_iff
#print axioms actual_six_sphere_tangent_rank
#print axioms actual_six_sphere_cross_is_tangent
#print axioms actualS6EmbeddedJ
#print axioms actual_six_sphere_embedded_J_apply
#print axioms actual_six_sphere_embedded_J_sq
#print axioms actual_six_sphere_embedded_J_isometry
#print axioms actual_six_sphere_embedded_extension_smooth
end CannasHarness.Chapter13ActualSixSphere

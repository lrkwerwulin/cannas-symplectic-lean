import CannasHarness.CodexAIGCChapter21SphereGenerator

/-! Cannas da Silva §21.4, PDF 137:b009: the native round-area contraction.
The orientation and scale are fixed by the scalar triple product in
PDF 58:b002. No bundle smoothness or integral is asserted. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff BigOperators
open Metric
namespace CannasHarness.Smooth.Ch21SphereRotation
open Ch18Pendulum

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

/-- Differential of the actual unit sphere inclusion. -/
def spherePush (x : Sphere) : TangentSpace (𝓡 2) x →L[ℝ] Ambient :=
  mfderiv (𝓡 2) 𝓘(ℝ, Ambient) (fun y : Sphere ↦ y.val) x

/-- Height on the actual sphere. -/
def height (x : Sphere) : ℝ := x.val 2

/-- Outward-oriented unit round area, evaluated on native tangent vectors.
This is the coordinate expansion of the printed scalar triple product. -/
def roundArea (x : Sphere) (v w : TangentSpace (𝓡 2) x) : ℝ :=
  let a := spherePush x v
  let b := spherePush x w
  x.val 0 * (a 1 * b 2 - a 2 * b 1) +
  x.val 1 * (a 2 * b 0 - a 0 * b 2) +
  x.val 2 * (a 0 * b 1 - a 1 * b 0)

private theorem spherePush_dot (x : Sphere) (w : TangentSpace (𝓡 2) x) :
    x.val 0 * spherePush x w 0 + x.val 1 * spherePush x w 1 +
      x.val 2 * spherePush x w 2 = 0 := by
  have h : spherePush x w ∈ (ℝ ∙ x.val)ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := 2) x]
    exact ⟨w, rfl⟩
  have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp h
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hi
  simpa [mul_comm] using hi

private theorem sphere_unit_sq (x : Sphere) :
    x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h := congrArg (fun r : ℝ ↦ r ^ 2) (mem_sphere_zero_iff_norm.mp x.property)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h

/-- The unscaled outward convention gives positive height differential,
also at either pole. -/
theorem roundArea_axialGenerator (x : Sphere) (w : TangentSpace (𝓡 2) x) :
    roundArea x (axialGenerator x) w = mfderiv (𝓡 2) 𝓘(ℝ, ℝ) height x w := by
  let L : Ambient →L[ℝ] ℝ := EuclideanSpace.proj 2
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ∞ (fun y : Sphere ↦ y.val) :=
    contMDiff_coe_sphere
  have hH : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) height x w = spherePush x w 2 := by
    change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (L ∘ fun y : Sphere ↦ y.val) x) w = _
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt (hc.mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hH]
  unfold roundArea
  rw [show spherePush x (axialGenerator x) = WithLp.toLp 2 ![-x.val 1, x.val 0, 0] from
    inclusion_mfderiv_axialGenerator x]
  change x.val 0 * (x.val 0 * spherePush x w 2 - 0 * spherePush x w 1) +
    x.val 1 * (0 * spherePush x w 0 - (-x.val 1) * spherePush x w 2) +
    x.val 2 * ((-x.val 1) * spherePush x w 1 - x.val 0 * spherePush x w 0) = spherePush x w 2
  nlinarith only [congrArg (fun t : ℝ ↦ x.val 2 * t) (spherePush_dot x w),
    congrArg (fun t : ℝ ↦ spherePush x w 2 * t) (sphere_unit_sq x)]

#print axioms roundArea
#print axioms spherePush_dot
#print axioms roundArea_axialGenerator
end CannasHarness.Smooth.Ch21SphereRotation

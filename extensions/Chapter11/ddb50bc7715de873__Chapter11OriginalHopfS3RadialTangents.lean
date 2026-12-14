import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The actual ambient Euclidean radius and its tangent plane for
the unit S³ in Cannas, §11.1 physical PDF p. 71 b012.
No manifold chart, abstract substitute sphere or contact form is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open scoped BigOperators InnerProductSpace
namespace CannasHarness.Smooth.Ch11OriginalHopfPositive

abbrev Ambient := EuclideanSpace ℝ (Fin 4)
abbrev ActualUnitSphere := ↥(Metric.sphere (0 : Ambient) 1)

def actualSquaredRadius (p : Ambient) : ℝ := ∑ i, (p i)^2

def actualRadialDerivative (p : Ambient) : Ambient →L[ℝ] ℝ :=
  ∑ i : Fin 4, (2 * p i) • EuclideanSpace.proj i

theorem actual_radius_squared_is_real_euclidean (p : Ambient) :
    actualSquaredRadius p = ‖p‖^2 := (EuclideanSpace.real_norm_sq_eq p).symm

theorem actual_unit_sphere_norm (p : ActualUnitSphere) : ‖p.1‖ = 1 := by
  have h : dist p.1 (0 : Ambient) = 1 := p.2
  rwa [dist_zero_right] at h

theorem actual_radius_squared_derivative (p : Ambient) :
    HasFDerivAt actualSquaredRadius (actualRadialDerivative p) p := by
  unfold actualSquaredRadius actualRadialDerivative
  refine HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) ?_
  intro i _
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := p)
  change HasFDerivAt (𝕜 := ℝ) (fun z : Ambient => z i) (EuclideanSpace.proj (𝕜 := ℝ) i) p at h
  simpa only [Nat.reduceSub, pow_one, two_nsmul, two_mul] using h.pow 2

theorem actual_radial_linear_apply (p v : Ambient) :
    actualRadialDerivative p v = 2 * ⟪p,v⟫_ℝ := by
  simp only [actualRadialDerivative, sum_apply, smul_apply,
    smul_eq_mul, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc 2 _ _)

def IsActualSphereTangent (p : ActualUnitSphere) (v : Ambient) : Prop :=
  fderiv ℝ actualSquaredRadius p.1 v = 0

theorem actual_sphere_tangent_iff_orthogonal (p : ActualUnitSphere) (v : Ambient) :
    IsActualSphereTangent p v ↔ ⟪p.1,v⟫_ℝ = 0 := by
  unfold IsActualSphereTangent
  rw [(actual_radius_squared_derivative p.1).fderiv, actual_radial_linear_apply,
    mul_eq_zero, or_iff_right (show (2 : ℝ) ≠ 0 by norm_num)]

theorem actual_velocity_of_unit_sphere_curve_is_tangent
    (γ : ℝ → ActualUnitSphere) (v : Ambient)
    (hv : HasDerivAt (fun t => (γ t).1) v 0) : IsActualSphereTangent (γ 0) v := by
  have hrad := (actual_radius_squared_derivative (γ 0).1).comp_hasDerivAt 0 hv
  have hone : (actualSquaredRadius ∘ fun t => (γ t).1) = fun _ : ℝ => (1 : ℝ) := by
    funext t
    rw [Function.comp_apply, actual_radius_squared_is_real_euclidean, actual_unit_sphere_norm, one_pow]
  rw [hone] at hrad
  unfold IsActualSphereTangent
  rw [(actual_radius_squared_derivative (γ 0).1).fderiv]
  exact hrad.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))

#print axioms actual_radius_squared_derivative
#print axioms actual_sphere_tangent_iff_orthogonal
#print axioms actual_velocity_of_unit_sphere_curve_is_tangent
end CannasHarness.Smooth.Ch11OriginalHopfPositive

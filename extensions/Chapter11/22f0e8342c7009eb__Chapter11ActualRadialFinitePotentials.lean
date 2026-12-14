import CannasHarness.Chapter11ActualFiniteMeshParameterFTC
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The literal radial finite potentials for an actual smooth closed
covector, and their derivatives. Closedness interchanges the two true
Fréchet derivative slots, so the derivative averages have a genuine
one-variable bounded-endpoint interpretation on every compact block. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped ContDiff Topology BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Cov" => (V →L[ℝ] ℝ)

def actualRayPoint (p x : V) (t : ℝ) : V := p + t • (x-p)

def actualRadialIntegrand (A : V → Cov) (p x : V) (t : ℝ) : ℝ :=
  A (actualRayPoint p x t) (x-p)

def actualRayBoundaryCovector (A : V → Cov) (p : V) (z : V × ℝ) : Cov :=
  z.2 • A (actualRayPoint p z.1 z.2)

def actualRayCovectorDerivative (A : V → Cov) (p : V) (z : V × ℝ) : Cov :=
  A (actualRayPoint p z.1 z.2) + z.2 • fderiv ℝ A (actualRayPoint p z.1 z.2) (z.1-p)

def actualFiniteRadialPotential (A : V → Cov) (p : V) (n : ℕ) (x : V) : ℝ :=
  meshAverage (actualRadialIntegrand A p x) (n+1)

def actualFiniteRadialGradient (A : V → Cov) (p : V) (n : ℕ) (x : V) : Cov :=
  meshAverage (fun t => actualRayCovectorDerivative A p (x,t)) (n+1)

theorem actual_ray_point_at_zero (p x : V) : actualRayPoint p x 0 = p := by
  simp [actualRayPoint]

theorem actual_ray_point_at_one (p x : V) : actualRayPoint p x 1 = x := by
  simp [actualRayPoint]

theorem actual_ray_point_joint_smooth (p : V) :
    ContDiff ℝ ∞ (fun z : V × ℝ => actualRayPoint p z.1 z.2) := by
  unfold actualRayPoint
  exact contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

theorem actual_ray_in_star_domain {p x : V} {U : Set V}
    (hU : StarConvex ℝ p U) (hx : x ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    actualRayPoint p x t ∈ U :=
  hU.add_smul_sub_mem hx ht.1 ht.2

theorem actual_ray_temporal_derivative (p x : V) (t : ℝ) :
    HasDerivAt (actualRayPoint p x) (x-p) t := by
  unfold actualRayPoint
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (x-p)).const_add p

theorem actual_ray_spatial_derivative (p x : V) (t : ℝ) :
    HasFDerivAt (fun y => actualRayPoint p y t) (t • ContinuousLinearMap.id ℝ V) x :=
  (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p

theorem actual_ray_boundary_has_derivative
    {A : V → Cov} {p x : V} {t : ℝ}
    (hA : DifferentiableAt ℝ A (actualRayPoint p x t)) :
    HasDerivAt (fun r => actualRayBoundaryCovector A p (x,r))
      (actualRayCovectorDerivative A p (x,t)) t := by
  have h := hA.hasFDerivAt.comp_hasDerivAt t (actual_ray_temporal_derivative p x t)
  have hp := (hasDerivAt_id t).smul h
  change HasDerivAt ((id : ℝ → ℝ) • (A ∘ actualRayPoint p x))
    (A (actualRayPoint p x t) + t • fderiv ℝ A (actualRayPoint p x t) (x-p)) t
  simpa only [id_eq, Function.comp_apply, one_smul, add_comm] using hp

theorem actual_radial_integrand_spatial_closed_derivative
    {A : V → Cov} {p x : V} {t : ℝ}
    (hA : DifferentiableAt ℝ A (actualRayPoint p x t))
    (hs : ∀ v w, fderiv ℝ A (actualRayPoint p x t) v w =
      fderiv ℝ A (actualRayPoint p x t) w v) :
    HasFDerivAt (fun y => actualRadialIntegrand A p y t)
      (actualRayCovectorDerivative A p (x,t)) x := by
  have h₁ := hA.hasFDerivAt.comp x (actual_ray_spatial_derivative p x t)
  have h₂ : HasFDerivAt (fun y => y-p) (ContinuousLinearMap.id ℝ V) x :=
    (hasFDerivAt_id x).sub_const p
  have h := h₁.clm_apply h₂
  have hD :
      (A (actualRayPoint p x t)).comp (ContinuousLinearMap.id ℝ V) +
        ((fderiv ℝ A (actualRayPoint p x t)).comp (t • ContinuousLinearMap.id ℝ V)).flip (x-p) =
          actualRayCovectorDerivative A p (x,t) := by
    apply ContinuousLinearMap.ext
    intro v
    change A (actualRayPoint p x t) v + fderiv ℝ A (actualRayPoint p x t) (t • v) (x-p) =
      A (actualRayPoint p x t) v + t * fderiv ℝ A (actualRayPoint p x t) (x-p) v
    rw [map_smul, smul_apply, smul_eq_mul, hs v (x-p)]
  change HasFDerivAt (fun y => A (actualRayPoint p y t) (y-p)) _ x
  rw [← hD]
  exact h

theorem actual_finite_radial_potential_has_true_gradient
    {U : Set V} (hU : IsOpen U) {p x : V} (hStar : StarConvex ℝ p U) (hx : x ∈ U)
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v)
    (n : ℕ) :
    HasFDerivAt (actualFiniteRadialPotential A p n) (actualFiniteRadialGradient A p n x) x := by
  have hS := HasFDerivAt.fun_sum (u := Finset.range (n+1))
    (A := fun k y => actualRadialIntegrand A p y (meshPoint (n+1) k))
    (A' := fun k => actualRayCovectorDerivative A p (x,meshPoint (n+1) k))
    (x := x) (fun k hk => by
      have hq := actual_ray_in_star_domain hStar hx
        (actual_mesh_cell_left_mem (Nat.succ_pos n) (Finset.mem_range.1 hk))
      exact actual_radial_integrand_spatial_closed_derivative
        ((hA.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)) (hclosed _ hq))
  exact hS.const_smul (meshWidth (n+1))

theorem actual_finite_radial_potential_at_center (A : V → Cov) (p : V) (n : ℕ) :
    actualFiniteRadialPotential A p n p = 0 := by
  simp [actualFiniteRadialPotential, meshAverage, actualRadialIntegrand, actualRayPoint]

theorem actual_ray_covector_derivative_continuous_on_domain
    {U : Set V} (hU : IsOpen U) {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U) (p : V) :
    ContinuousOn (actualRayCovectorDerivative A p)
      ((fun z : V × ℝ => actualRayPoint p z.1 z.2) ⁻¹' U) := by
  let R := fun z : V × ℝ => actualRayPoint p z.1 z.2
  have hR : Continuous R := (actual_ray_point_joint_smooth p).continuous
  have hA' : ContinuousOn (fderiv ℝ A) U :=
    (hA.fderiv_of_isOpen (m := 0) hU (by
      change ((1 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      exact WithTop.coe_le_coe.mpr le_top)).continuousOn
  have hh : ContinuousOn (fun z : V × ℝ => fderiv ℝ A (R z) (z.1-p)) (R ⁻¹' U) :=
    ((hA'.comp hR.continuousOn fun _ h => h).clm_apply
      (continuous_fst.sub continuous_const).continuousOn)
  exact (hA.continuousOn.comp hR.continuousOn (fun _ h => h)).add
    (continuous_snd.continuousOn.smul hh)

theorem actual_radial_gradients_converge_on_every_compact_subdomain
    {U K : Set V} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {p : V} (hStar : StarConvex ℝ p U) {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U) :
    TendstoUniformlyOn (actualFiniteRadialGradient A p) A atTop K := by
  have hOK : K ×ˢ Icc (0 : ℝ) 1 ⊆ ((fun z : V × ℝ => actualRayPoint p z.1 z.2) ⁻¹' U) :=
    fun z hz => actual_ray_in_star_domain hStar (hKU hz.1) hz.2
  have hs := actual_equal_mesh_uniform_on_compact_parameters hK
    ((actual_ray_covector_derivative_continuous_on_domain hU hA p).mono hOK)
    (F := actualRayBoundaryCovector A p) (fun x hx t ht => by
      have hq : actualRayPoint p x t ∈ U := actual_ray_in_star_domain hStar (hKU hx) ht
      exact actual_ray_boundary_has_derivative
        ((hA.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)))
  have he : (fun x : V => actualRayBoundaryCovector A p (x,1) -
      actualRayBoundaryCovector A p (x,0)) = A := by
    funext x
    simp [actualRayBoundaryCovector, actual_ray_point_at_one]
  rw [he] at hs
  exact hs

#print axioms actual_ray_boundary_has_derivative
#print axioms actual_radial_integrand_spatial_closed_derivative
#print axioms actual_finite_radial_potential_has_true_gradient
#print axioms actual_radial_gradients_converge_on_every_compact_subdomain
end CannasHarness.Smooth.Ch11ActualRadialMesh


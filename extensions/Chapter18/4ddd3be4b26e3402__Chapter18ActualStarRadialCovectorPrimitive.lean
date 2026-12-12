import CannasHarness.Chapter18ActualLocalFixedIntervalDifferentiation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Normalized scalar primitive of an actual smooth closed covector
field on a star-shaped open set. The scalar is the literal radial
integral and derivatives are proved by differentiation and FTC. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2050000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Smooth.Ch18RadialPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Cov" => (E→L[ℝ]ℝ)

def starRadialPoint (p x : E) (t : ℝ) : E := p+t • (x-p)

def starRadialIntegrand (A : E→Cov) (p : E) (q : E×ℝ) : ℝ :=
  A (starRadialPoint p q.1 q.2) (q.1-p)

def starRadialPotential (A : E→Cov) (p x : E) : ℝ :=
  ∫ t in (0:ℝ)..1, starRadialIntegrand A p (x,t)

theorem starRadialPotential_at_center (A : E→Cov) (p : E) :
    starRadialPotential A p p=0 := by
  simp [starRadialPotential,starRadialIntegrand,starRadialPoint]

private theorem radialJoint_smooth (p : E) :
    ContDiff ℝ ∞ (fun q : E×ℝ => starRadialPoint p q.1 q.2) := by
  change ContDiff ℝ ∞ (fun q : E×ℝ => p+q.2 • (q.1-p))
  exact contDiff_const.add (contDiff_snd.smul (contDiff_fst.sub contDiff_const))

private theorem star_radial_integrand_smooth_open (A : E→Cov) (p : E)
    {U : Set E} (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (starRadialIntegrand A p) ((fun q : E×ℝ => starRadialPoint p q.1 q.2) ⁻¹' U) := by
  have h := hA.comp (radialJoint_smooth p).contDiffOn (fun _ hz => hz)
  exact h.clm_apply (contDiff_fst.sub contDiff_const).contDiffOn

theorem actual_radial_integrand_spatial_derivative
    (A : E→Cov) (p x : E) (t : ℝ) (u : E)
    (hA : DifferentiableAt ℝ A (starRadialPoint p x t))
    (hF : DifferentiableAt ℝ (starRadialIntegrand A p) (x,t)) :
    fixedIntervalSpatialDerivative (starRadialIntegrand A p) x t u =
      A (starRadialPoint p x t) u + fderiv ℝ A (starRadialPoint p x t) (t • u) (x-p) := by
  have hR : HasFDerivAt (fun y : E => starRadialPoint p y t)
      (t • ContinuousLinearMap.id ℝ E) x :=
    (((hasFDerivAt_id x).sub_const p).const_smul t).const_add p
  have hC := hA.hasFDerivAt.comp x hR
  have hVar : HasFDerivAt (fun y : E => y-p) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const p
  have hE := (fixedIntervalSpatialDerivative_hasFDerivAt (starRadialIntegrand A p) x t hF).unique
    (hC.clm_apply hVar)
  exact DFunLike.congr_fun hE u

private theorem actual_radial_integrand_deriv_as_time_boundary
    (A : E→Cov) (p x : E) (t : ℝ) (u : E)
    (hA : DifferentiableAt ℝ A (starRadialPoint p x t))
    (hF : DifferentiableAt ℝ (starRadialIntegrand A p) (x,t))
    (hSym : ∀ v w : E, fderiv ℝ A (starRadialPoint p x t) v w =
        fderiv ℝ A (starRadialPoint p x t) w v) :
    HasDerivAt (fun r : ℝ => r * A (starRadialPoint p x r) u)
      (fixedIntervalSpatialDerivative (starRadialIntegrand A p) x t u) t := by
  have hR : HasDerivAt (fun r : ℝ => starRadialPoint p x r) (x-p) t := by
    change HasDerivAt (fun r : ℝ => p+r • (x-p)) (x-p) t
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const (x-p)).const_add p
  have hD := hA.hasFDerivAt.comp_hasDerivAt t hR
  let L : Cov→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have ht : HasDerivAt (fun r : ℝ => A (starRadialPoint p x r) u)
      (fderiv ℝ A (starRadialPoint p x t) (x-p) u) t :=
    L.hasFDerivAt.comp_hasDerivAt t hD
  rw [actual_radial_integrand_spatial_derivative A p x t u hA hF]
  have hm := (hasDerivAt_id t).mul ht
  have he : A (starRadialPoint p x t) u +
      fderiv ℝ A (starRadialPoint p x t) (t • u) (x-p) =
      1 * A (starRadialPoint p x t) u +
      t * fderiv ℝ A (starRadialPoint p x t) (x-p) u := by
    rw [map_smul,smul_apply,smul_eq_mul,hSym u (x-p)]
    ring
  rw [he]
  exact hm

variable [FiniteDimensional ℝ E]

/-- The derivative of the genuine radial-interval function, no
endpoint law or analytic differential premise for the primitive. -/
theorem actual_star_radial_potential_hasFDerivAt
    (A : E→Cov) (p : E) {U : Set E} (hU : IsOpen U) (hStar : StarConvex ℝ p U)
    (hA : ContDiffOn ℝ ∞ A U)
    (hSym : ∀ x∈U, ∀ u v : E, fderiv ℝ A x u v=fderiv ℝ A x v u)
    (x : E) (hx : x∈U) : HasFDerivAt (starRadialPotential A p) (A x) x := by
  let F := starRadialIntegrand A p
  let W := (fun q : E×ℝ => starRadialPoint p q.1 q.2) ⁻¹' U
  let D := fixedIntervalSpatialDerivative F
  have hW : IsOpen W := hU.preimage (radialJoint_smooth p).continuous
  have hF : ContDiffOn ℝ ∞ F W := star_radial_integrand_smooth_open A p hA
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let S := Metric.closedBall x (ε/2)
  have hSn : S∈𝓝 x := Metric.closedBall_mem_nhds x (half_pos hε)
  have hS : IsCompact S := isCompact_closedBall x (ε/2)
  have hSU : S⊆U := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hRect : S×ˢIcc (0:ℝ) 1 ⊆ W := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    exact hStar.add_smul_sub_mem (hSU hz) ht.1 ht.2
  obtain ⟨hI,hK⟩ := actual_fixed_interval_integral_differentiable F hW hF x hS hSn hRect
  have hDer : (∫ t in (0:ℝ)..1, D x t)=A x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.intervalIntegral_apply hI]
    have hQ : ContinuousOn (D x) (Icc (0:ℝ) 1) :=
      (fixedIntervalSpatialDerivative_continuousOn F hW hF).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => hRect ⟨mem_of_mem_nhds hSn,ht⟩)
    have hEval : ContinuousOn (fun t : ℝ => D x t u) (Icc (0:ℝ) 1) :=
      (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hQ
    have hInt : IntervalIntegrable (fun t : ℝ => D x t u) volume 0 1 :=
      hEval.intervalIntegrable_of_Icc zero_le_one
    have hDt : ∀ t∈uIcc (0:ℝ) 1, HasDerivAt
        (fun r : ℝ => r * A (starRadialPoint p x r) u) (D x t u) t := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      have hRU : starRadialPoint p x t∈U := hStar.add_smul_sub_mem hx ht.1 ht.2
      have hFq : (x,t)∈W := hRU
      exact actual_radial_integrand_deriv_as_time_boundary A p x t u
        ((hA.contDiffAt (hU.mem_nhds hRU)).differentiableAt (by simp))
        ((hF.contDiffAt (hW.mem_nhds hFq)).differentiableAt (by simp)) (hSym _ hRU)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDt hInt]
    simp [starRadialPoint]
  rw [hDer] at hK
  exact hK

theorem actual_star_radial_potential_smooth_and_normalized
    (A : E→Cov) (p : E) {U : Set E} (hU : IsOpen U) (hStar : StarConvex ℝ p U)
    (hA : ContDiffOn ℝ ∞ A U)
    (hSym : ∀ x∈U, ∀ u v : E, fderiv ℝ A x u v=fderiv ℝ A x v u) :
    ContDiffOn ℝ ∞ (starRadialPotential A p) U ∧ starRadialPotential A p p=0 ∧
      ∀ x∈U, HasFDerivAt (starRadialPotential A p) (A x) x := by
  have hD : ∀ x∈U, HasFDerivAt (starRadialPotential A p) (A x) x :=
    fun x hx => actual_star_radial_potential_hasFDerivAt A p hU hStar hA hSym x hx
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen hU).2 ⟨?_,?_⟩,
    starRadialPotential_at_center A p,hD⟩
  · intro x hx
    exact (hD x hx).differentiableAt.differentiableWithinAt
  · exact hA.congr (fun x hx => (hD x hx).fderiv)

#print axioms starRadialPotential_at_center
#print axioms actual_radial_integrand_spatial_derivative
#print axioms actual_star_radial_potential_hasFDerivAt
#print axioms actual_star_radial_potential_smooth_and_normalized
end CannasHarness.Smooth.Ch18RadialPrimitive

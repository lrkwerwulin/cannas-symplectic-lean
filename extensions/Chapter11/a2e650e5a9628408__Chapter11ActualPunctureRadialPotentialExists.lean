import CannasHarness.Chapter11ActualRadialPointwiseLimits
import CannasHarness.Chapter11ActualS3PuncturedSlitPrimitive
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A true scalar local radial Poincaré potential, constructed as the
limit of the actual closed-covector mesh primitives. Applied on the
same two open slit stars, it yields a genuine smooth potential on
their punctured three-dimensional union without prescribing one. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped ContDiff Topology

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
local notation "Cov" => (V →L[ℝ] ℝ)

theorem actual_limit_radial_potential_has_true_derivative
    {U : Set V} (hU : IsOpen U) {p x : V} (hStar : StarConvex ℝ p U) (hx : x ∈ U)
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v) :
    HasFDerivAt (actualLimitRadialPotential A p) (A x) x := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let B := Metric.ball x (r/2)
  let K := Metric.closedBall x (r/2)
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hKU : K ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hu := (actual_radial_gradients_converge_on_every_compact_subdomain
    hU hK hKU hStar hA).mono hBK
  exact hasFDerivAt_of_tendstoUniformlyOn (s := B) Metric.isOpen_ball hu
    (fun n y hy => actual_finite_radial_potential_has_true_gradient hU hStar (hKU (hBK hy)) hA hclosed n)
    (fun y hy => actual_finite_radial_potentials_converge_on_star_domain hU hStar (hKU (hBK hy)) hA hclosed)
    (Metric.mem_ball_self (half_pos hr))

theorem actual_limit_radial_potential_is_smooth_and_primitive
    {U : Set V} (hU : IsOpen U) {p : V} (hStar : StarConvex ℝ p U)
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v) :
    ContDiffOn ℝ ∞ (actualLimitRadialPotential A p) U ∧
      ∀ x ∈ U, HasFDerivAt (actualLimitRadialPotential A p) (A x) x := by
  have hD : ∀ x ∈ U, HasFDerivAt (actualLimitRadialPotential A p) (A x) x :=
    fun _ hx => actual_limit_radial_potential_has_true_derivative hU hStar hx hA hclosed
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen hU).2 ⟨?_,?_⟩,hD⟩
  · exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  · exact hA.congr (fun x hx => (hD x hx).fderiv)

end Generic

open Ch11ActualS3Slit

theorem actual_punctured_three_space_closed_covector_has_true_potential
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A ({0}ᶜ : Set V))
    (hclosed : ∀ y ∈ ({0}ᶜ : Set V), ∀ v w,
      fderiv ℝ A y v w = fderiv ℝ A y w v) :
    ∃ f : V → ℝ, ContDiffOn ℝ ∞ f ({0}ᶜ : Set V) ∧
      ∀ x : V, x ≠ 0 → HasFDerivAt f (A x) x := by
  have hplus : slitStar 1 ⊆ ({0}ᶜ : Set V) := by
    rw [← actual_star_slits_cover_puncture]
    exact subset_union_left
  have hminus : slitStar (-1) ⊆ ({0}ᶜ : Set V) := by
    rw [← actual_star_slits_cover_puncture]
    exact subset_union_right
  obtain ⟨hP,hPD⟩ := actual_limit_radial_potential_is_smooth_and_primitive
    (actual_slit_star_open 1) (actual_slit_starConvex one_ne_zero) (hA.mono hplus)
    (fun y hy => hclosed y (hplus hy))
  obtain ⟨hM,hMD⟩ := actual_limit_radial_potential_is_smooth_and_primitive
    (actual_slit_star_open (-1)) (actual_slit_starConvex (by norm_num : (-1 : ℝ) ≠ 0)) (hA.mono hminus)
    (fun y hy => hclosed y (hminus hy))
  exact actual_punctured_overlap_glue_local_primitive A _ _ hPD hMD hP hM

#print axioms actual_limit_radial_potential_has_true_derivative
#print axioms actual_limit_radial_potential_is_smooth_and_primitive
#print axioms actual_punctured_three_space_closed_covector_has_true_potential
end CannasHarness.Smooth.Ch11ActualRadialMesh


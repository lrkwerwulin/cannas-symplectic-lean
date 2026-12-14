import CannasHarness.Chapter11ActualRadialFinitePotentials
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

/-! Pointwise convergence of the actual normalized radial potentials:
uniform gradient estimates on each true compact segment and ordinary
mean value give completeness. No primitive existence is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Cov" => (V →L[ℝ] ℝ)

theorem actual_true_real_segment_compact (p x : V) : IsCompact (segment ℝ p x) := by
  rw [segment_eq_image' ℝ p x]
  exact isCompact_Icc.image (continuous_const.add (continuous_id.smul continuous_const))

theorem actual_finite_radial_potentials_cauchy_on_star_domain
    {U : Set V} (hU : IsOpen U) {p x : V} (hStar : StarConvex ℝ p U) (hx : x ∈ U)
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v) :
    CauchySeq (fun n => actualFiniteRadialPotential A p n x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let K := segment ℝ p x
  let δ := ε / (‖x-p‖ + 1) / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hKU : K ⊆ U := hStar.segment_subset hx
  have hg := actual_radial_gradients_converge_on_every_compact_subdomain hU
    (actual_true_real_segment_compact p x) hKU hStar hA
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hg δ hδ)
  refine ⟨N, fun m hm n hn => ?_⟩
  let R : V → ℝ := fun y => actualFiniteRadialPotential A p m y -
    actualFiniteRadialPotential A p n y
  have hDer : ∀ y ∈ K, HasFDerivAt R
      (actualFiniteRadialGradient A p m y - actualFiniteRadialGradient A p n y) y :=
    fun y hy => (actual_finite_radial_potential_has_true_gradient hU hStar (hKU hy) hA hclosed m).sub
      (actual_finite_radial_potential_has_true_gradient hU hStar (hKU hy) hA hclosed n)
  have hbound : ∀ y ∈ K, ‖fderiv ℝ R y‖ ≤ δ+δ := by
    intro y hy
    have hm' := hN m hm y hy
    have hn' := hN n hn y hy
    rw [dist_eq_norm] at hm' hn'
    rw [(hDer y hy).fderiv]
    let a := A y
    let b := actualFiniteRadialGradient A p m y
    let c := actualFiniteRadialGradient A p n y
    change ‖b-c‖ ≤ δ+δ
    have he : b-c = -(a-b)+(a-c) := by abel
    rw [he]
    exact (by
      have hh := norm_add_le (-(a-b)) (a-c)
      rw [norm_neg] at hh
      exact hh.trans (add_le_add hm'.le hn'.le))
  have hM := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hDer y hy).differentiableAt) hbound (convex_segment (𝕜 := ℝ) p x)
      (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
  have hp0 : R p = 0 := by
    simp [R, actual_finite_radial_potential_at_center]
  rw [hp0,sub_zero] at hM
  rw [dist_eq_norm]
  change ‖R x‖ < ε
  refine hM.trans_lt ?_
  calc
    _ ≤ (δ+δ) * (‖x-p‖+1) :=
      mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hδ.le hδ.le)
    _ = ε/2 := by
      have ho : ‖x-p‖ + 1 ≠ 0 := by positivity
      dsimp [δ]
      field_simp
      ring
    _ < _ := half_lt_self hε

def actualLimitRadialPotential (A : V → Cov) (p x : V) : ℝ :=
  limUnder atTop (fun n : ℕ => actualFiniteRadialPotential A p n x)

theorem actual_finite_radial_potentials_converge_on_star_domain
    {U : Set V} (hU : IsOpen U) {p x : V} (hStar : StarConvex ℝ p U) (hx : x ∈ U)
    {A : V → Cov} (hA : ContDiffOn ℝ ∞ A U)
    (hclosed : ∀ y ∈ U, ∀ v w, fderiv ℝ A y v w = fderiv ℝ A y w v) :
    Tendsto (fun n : ℕ => actualFiniteRadialPotential A p n x) atTop
      (𝓝 (actualLimitRadialPotential A p x)) :=
  (actual_finite_radial_potentials_cauchy_on_star_domain hU hStar hx hA hclosed).tendsto_limUnder

#print axioms actual_finite_radial_potentials_cauchy_on_star_domain
#print axioms actual_finite_radial_potentials_converge_on_star_domain
end CannasHarness.Smooth.Ch11ActualRadialMesh


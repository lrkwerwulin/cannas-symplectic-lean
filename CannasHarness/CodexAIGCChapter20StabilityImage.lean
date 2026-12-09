import CannasHarness.CodexAIGCChapter20GlobalTransform
import Mathlib.Analysis.Convex.Deriv

/-! # The image of the Legendre transform
Cannas da Silva §20.2, Proposition 20.7, physical PDF 130:b006.
The image equality is proved here, not the full diffeomorphism onto it. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem convex_ray (F : V → ℝ) (hF : HessianPositive F) (p u : V) :
    ConvexOn ℝ univ (fun t : ℝ ↦ F (p + t • u)) := by
  let a := fun t : ℝ ↦ p + t • u
  let g := fun t : ℝ ↦ F (a t)
  let g₁ := fun t : ℝ ↦ fderiv ℝ F (a t) u
  have ha (t : ℝ) : HasDerivAt a u t := by
    simpa [a] using ((hasDerivAt_id t).smul_const u).const_add p
  have hg (t : ℝ) : HasDerivAt g (g₁ t) t :=
    ((hF.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ha t))
  have hd : Differentiable ℝ (fderiv ℝ F) := by
    have hn : (1 : ℕ∞ω) + 1 ≤ ∞ := by norm_num; exact WithTop.coe_le_coe.mpr le_top
    exact (hF.1.fderiv_right hn).differentiable one_ne_zero
  have hg₁ (t : ℝ) : HasDerivAt g₁ (hessianQuadratic F (a t) u) t := by
    have hh := (hd (a t)).hasFDerivAt.comp_hasDerivAt t (ha t)
    simpa [g₁, hessianQuadratic] using hh.clm_apply (hasDerivAt_const t u)
  have he : deriv g = g₁ := funext fun t ↦ (hg t).deriv
  apply convexOn_univ_of_deriv2_nonneg (fun t ↦ (hg t).differentiableAt)
  · rw [he]
    exact fun t ↦ (hg₁ t).differentiableAt
  · intro t
    change 0 ≤ deriv (deriv g) t
    rw [he, (hg₁ t).deriv]
    by_cases hu : u = 0
    · simp [hessianQuadratic, hu]
    · exact (hF.2 _ _ hu).le

/-- A critical point of a positive-Hessian function forces coercivity
on a finite-dimensional real vector space. The uniform radial growth
rate comes from its positive gap on the compact unit sphere. -/
theorem coercive_of_critical (F : V → ℝ) (hF : HessianPositive F)
    (p : V) (hp : fderiv ℝ F p = 0) : Tendsto F (cocompact V) atTop := by
  have hlim : Tendsto (fun x : V ↦ ‖x - p‖) (cocompact V) atTop := by
    simpa only [dist_eq_norm] using tendsto_dist_right_cocompact_atTop p
  by_cases hs : (Metric.sphere p 1).Nonempty
  · obtain ⟨q, hq, hmin⟩ := (isCompact_sphere p 1).exists_isMinOn hs hF.1.continuous.continuousOn
    have hqne : q ≠ p := by intro h; simp [h] at hq
    let c := F q - F p
    have hc : 0 < c := sub_pos.mpr (hessianPositive_strict_minimum F hF p q hp hqne)
    apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp hlim) (max 1 ((b - F p) / c))] with x hx
    let r := ‖x - p‖
    have hr : 1 ≤ r := (le_max_left _ _).trans hx
    have hR : (b - F p) / c ≤ r := (le_max_right _ _).trans hx
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    let y := p + r⁻¹ • (x - p)
    have hy : y ∈ Metric.sphere p 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      change ‖p + r⁻¹ • (x - p) - p‖ = 1
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrpos)]
      exact inv_mul_cancel₀ hrpos.ne'
    have hgap : F q ≤ F y := hmin hy
    have hconv := convex_ray F hF p (x - p)
    have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hrpos.le
    have hinvle : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    have hupper := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
      (show 0 ≤ 1 - r⁻¹ by linarith) hinv (sub_add_cancel 1 r⁻¹)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, one_smul, add_zero,
      add_sub_cancel] at hupper
    change F y ≤ (1 - r⁻¹) * F p + r⁻¹ * F x at hupper
    have hmul := mul_le_mul_of_nonneg_left (hgap.trans hupper) hrpos.le
    have hre : r * r⁻¹ = 1 := mul_inv_cancel₀ hrpos.ne'
    have hbound := (div_le_iff₀ hc).mp hR
    dsimp [c] at hbound
    calc
      b ≤ F p + r * (F q - F p) := by nlinarith
      _ ≤ F x := by
        have h₁ := congrArg (fun v : ℝ ↦ v * F p) hre
        have h₂ := congrArg (fun v : ℝ ↦ v * F x) hre
        nlinarith
  · apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp hlim) 1] with x hx
    exfalso
    apply hs
    have hr : 0 < ‖x - p‖ := zero_lt_one.trans_le hx
    refine ⟨p + ‖x - p‖⁻¹ • (x - p), ?_⟩
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']

theorem range_transform_eq_stabilitySet (F : V → ℝ) (hF : HessianPositive F) :
    range (transform F) = stabilitySet F := by
  ext ell
  constructor
  · rintro ⟨p, rfl⟩
    let ell := transform F p
    let f := linearPerturbation F ell
    have hf : HessianPositive f := (hessianPositive_linearPerturbation_iff F ell).mpr hF
    have hzero : fderiv ℝ f p = 0 := by
      change fderiv ℝ (fun q : V ↦ F q - ell q) p = 0
      rw [fderiv_fun_sub (hF.1.differentiable (by simp) p) ell.differentiableAt, ell.fderiv]
      exact sub_self ell
    exact ⟨hf, coercive_of_critical f hf p hzero⟩
  · exact mem_range_transform_of_stable F hF ell

#print axioms coercive_of_critical
#print axioms range_transform_eq_stabilitySet
end CannasHarness.Legendre.Ch20

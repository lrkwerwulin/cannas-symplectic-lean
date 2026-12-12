import CannasHarness.Chapter19ActualHW14SphereAngleGeometry
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The spherical angle is a lower bound on the speed integral of every
smooth unit-valued curve. The regularized arccos(k·) argument is valid
also when the curve passes through either pole. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace Interval
namespace CannasHarness.Smooth.Ch19HW14

private theorem deriv_arccos_inside {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt Real.arccos (-(Real.sqrt (1-x^2)))⁻¹ x := by
  have h1 : -1 < x := hx.1
  have h2 : x < 1 := hx.2
  have hpos := mul_pos (show 0 < x+1 by linarith) (show 0 < 1-x by linarith)
  have hs : 0 < Real.sqrt (1-x^2) := Real.sqrt_pos.2 (by nlinarith)
  have hE : ∀ᶠ y in 𝓝 x, Real.cos (Real.arccos y) = y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact Real.cos_arccos hy.1 hy.2
  simpa only [Real.sin_arccos] using
    HasDerivAt.of_local_left_inverse Real.continuous_arccos.continuousAt
      (Real.hasDerivAt_cos (Real.arccos x))
      (show -Real.sin (Real.arccos x) ≠ 0 by rw [Real.sin_arccos]; exact neg_ne_zero.mpr hs.ne') hE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem unitCurve_inner_velocity_zero {g : ℝ → E} {t : ℝ} {v : E}
    (hv : HasDerivAt g v t) (hunit : ∀ t, ‖g t‖ = 1) :
    ⟪g t,v⟫_ℝ = 0 := by
  have h := HasDerivAt.inner ℝ hv hv
  have hconst : (fun s => ⟪g s,g s⟫_ℝ) = fun _ => 1 := by
    funext s
    exact inner_self_eq_one_of_norm_eq_one (hunit s)
  rw [hconst] at h
  have he := h.unique (hasDerivAt_const t (1:ℝ))
  linarith only [he,real_inner_comm (g t) v]

private theorem unitCurve_inner_velocity_abs_le {p q v : E}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hv : ⟪q,v⟫_ℝ = 0) :
    |⟪p,v⟫_ℝ| ≤ Real.sqrt (1-⟪p,q⟫_ℝ^2) * ‖v‖ := by
  have hc := abs_real_inner_le_norm (sphereTransverse q p) v
  have hI : ⟪sphereTransverse q p,v⟫_ℝ = ⟪p,v⟫_ℝ := by
    rw [sphereTransverse,inner_sub_left,real_inner_smul_left,hv,mul_zero,sub_zero]
  rw [hI,sphereTransverse_norm hq hp,sphereAngle,Real.sin_arccos] at hc
  simpa only [real_inner_comm q p] using hc

private theorem k_mul_mem_Ioo {k c : ℝ} (hk : k ∈ Ioo 0 1) (hc : |c| ≤ 1) :
    k*c ∈ Ioo (-1) 1 := by
  have h : |k*c| < 1 := by
    rw [abs_mul,abs_of_pos hk.1]
    exact (mul_le_mul_of_nonneg_left hc hk.1.le).trans_lt (by simpa using hk.2)
  exact abs_lt.mp h

private theorem sqrt_bound_regularized {k c : ℝ} (hk : k ∈ Ioo 0 1) (hc : |c| ≤ 1) :
    0 < Real.sqrt (1-(k*c)^2) ∧
    k*Real.sqrt (1-c^2) ≤ Real.sqrt (1-(k*c)^2) := by
  have hAbs : |k*c| < 1 := abs_lt.mpr (k_mul_mem_Ioo hk hc)
  have h1 : c^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have h2 : (k*c)^2 < 1 := by
    simpa only [sq_abs,one_pow] using pow_lt_pow_left₀ hAbs (abs_nonneg (k*c)) (by decide : 2 ≠ 0)
  have hk2 : k^2 ≤ 1 := by simpa using pow_le_pow_left₀ hk.1.le hk.2.le 2
  refine ⟨Real.sqrt_pos.2 (sub_pos.2 h2),?_⟩
  apply (sq_le_sq₀ (mul_nonneg hk.1.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).1
  rw [mul_pow,Real.sq_sqrt (sub_nonneg.2 h1),Real.sq_sqrt (sub_nonneg.2 h2.le)]
  nlinarith

theorem sphereAngle_le_ambient_speed_integral_regularized
    {p : E} (hp : ‖p‖ = 1) {g : ℝ → E} (hg : ∀ t, ‖g t‖ = 1)
    {a b k : ℝ} (hab : a < b) (hS : ContDiffOn ℝ ∞ g (Icc a b)) (hk : k ∈ Ioo 0 1) :
    Real.arccos (k*⟪p,g b⟫_ℝ) - Real.arccos (k*⟪p,g a⟫_ℝ) ≤
      ∫ t in a..b, ‖derivWithin g (Icc a b) t‖ := by
  let v := fun t => derivWithin g (Icc a b) t
  let c := fun t => ⟪p,g t⟫_ℝ
  let F := fun t => Real.arccos (k * c t)
  let r := fun t => Real.sqrt (1-(k*c t)^2)
  let D := fun t => (-(r t))⁻¹ * (k * ⟪p,v t⟫_ℝ)
  have hbnd (t : ℝ) : |c t| ≤ 1 := by
    simpa only [c,hp,hg t,mul_one] using abs_real_inner_le_norm p (g t)
  have hroot (t : ℝ) : 0 < r t := (sqrt_bound_regularized hk (hbnd t)).1
  have hv : ContinuousOn v (Icc a b) :=
    hS.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by simp)
  have hc : ContinuousOn c (Icc a b) := continuousOn_const.inner hS.continuousOn
  have hkc : ContinuousOn (fun t => k*c t) (Icc a b) := continuousOn_const.mul hc
  have hf : ContinuousOn F (Icc a b) := Real.continuous_arccos.comp_continuousOn hkc
  have hr : ContinuousOn r (Icc a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (hkc.pow 2))
  have hD : ContinuousOn D (Icc a b) := (hr.neg.inv₀ (fun t _ => neg_ne_zero.mpr (hroot t).ne')).mul
    (continuousOn_const.mul (continuousOn_const.inner hv))
  have hder (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt F (D t) t := by
    have hv' : HasDerivAt g (v t) t :=
      ((hS.differentiableOn (by simp) t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hc' : HasDerivAt c ⟪p,v t⟫_ℝ t := by
      simpa only [c,inner_zero_left,add_zero] using HasDerivAt.inner ℝ (hasDerivAt_const t p) hv'
    have hK := hc'.const_mul k
    have hd := deriv_arccos_inside (k_mul_mem_Ioo hk (hbnd t))
    have he := HasDerivAt.comp (h₂ := Real.arccos) (h := fun x => k*c x) t hd hK
    exact he
  have hDle (t : ℝ) (ht : t ∈ Ioo a b) : D t ≤ ‖v t‖ := by
    have hv' : HasDerivAt g (v t) t :=
      ((hS.differentiableOn (by simp) t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have h0 := unitCurve_inner_velocity_zero hv' hg
    have h1 : |⟪p,v t⟫_ℝ| ≤ Real.sqrt (1-(c t)^2) * ‖v t‖ :=
      unitCurve_inner_velocity_abs_le hp (hg t) h0
    calc
      D t ≤ |D t| := le_abs_self _
      _ = (k * |⟪p,v t⟫_ℝ|) / r t := by
        change |(-(r t))⁻¹ * (k*⟪p,v t⟫_ℝ)| = _
        rw [abs_mul,abs_inv,abs_neg,abs_of_pos (hroot t),abs_mul,abs_of_pos hk.1,div_eq_mul_inv,mul_comm]
      _ ≤ ‖v t‖ := by
        apply (div_le_iff₀ (hroot t)).2
        calc
          k * |⟪p,v t⟫_ℝ| ≤ k*(Real.sqrt (1-(c t)^2)*‖v t‖) :=
            mul_le_mul_of_nonneg_left h1 hk.1.le
          _ = (k*Real.sqrt (1-(c t)^2))*‖v t‖ := by ring
          _ ≤ r t*‖v t‖ :=
            mul_le_mul_of_nonneg_right (sqrt_bound_regularized hk (hbnd t)).2 (norm_nonneg _)
          _ = ‖v t‖*r t := mul_comm _ _
  change F b - F a ≤ ∫ t in a..b, ‖v t‖
  have hDI := hD.intervalIntegrable_of_Icc (μ := volume) hab.le
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hf hder hDI]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hab.le hDI
    (hv.norm.intervalIntegrable_of_Icc (μ := volume) hab.le) hDle

theorem sphereAngle_le_ambient_speed_integral
    {g : ℝ → E} (hg : ∀ t, ‖g t‖ = 1)
    {a b : ℝ} (hab : a < b) (hS : ContDiffOn ℝ ∞ g (Icc a b)) :
    sphereAngle (g a) (g b) ≤ ∫ t in a..b, ‖derivWithin g (Icc a b) t‖ := by
  let F := fun k : ℝ => Real.arccos (k*⟪g a,g b⟫_ℝ) - Real.arccos (k*⟪g a,g a⟫_ℝ)
  have hf : Continuous F :=
    (Real.continuous_arccos.comp (continuous_id.mul continuous_const)).sub
      (Real.continuous_arccos.comp (continuous_id.mul continuous_const))
  haveI : NeBot (𝓝[<] (1:ℝ)) := nhdsWithin_Iio_neBot le_rfl
  have hpos : ∀ᶠ k : ℝ in 𝓝[<] 1, 0 < k :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ k : ℝ in 𝓝[<] 1, k < 1 := self_mem_nhdsWithin
  have h := le_of_tendsto ((hf.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
    ((hpos.and hlt).mono (fun k hk =>
      sphereAngle_le_ambient_speed_integral_regularized (hg a) hg hab hS (k := k) hk))
  change F 1 ≤ _ at h
  have he : F 1 = sphereAngle (g a) (g b) := by
    dsimp only [F]
    rw [one_mul,one_mul]
    change sphereAngle (g a) (g b) - sphereAngle (g a) (g a) = _
    rw [sphereAngle_self (hg a),sub_zero]
  rwa [he] at h

#print axioms sphereAngle_le_ambient_speed_integral_regularized
#print axioms sphereAngle_le_ambient_speed_integral
end CannasHarness.Smooth.Ch19HW14

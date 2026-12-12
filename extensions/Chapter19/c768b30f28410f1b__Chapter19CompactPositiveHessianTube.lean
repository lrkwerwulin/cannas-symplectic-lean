import CannasHarness.Chapter19UniformHessianLocalMinimum
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Uniformity
namespace CannasHarness.Variation.Ch19CompactPositiveHessianTube
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev HessianOperator := (A × A) →L[ℝ] (A × A) →L[ℝ] ℝ

private theorem hessian_dist_eq_norm (S T : HessianOperator (A := A)) : dist S T = ‖T - S‖ := by
  change ‖-S + T‖ = ‖T - S‖
  have h : -S + T = T - S := by abel
  rw [h]

/-- Actual bilinear operator norm controls both arguments. -/
theorem norm_bilinear_le (T : HessianOperator (A := A)) (u v : A × A) :
    ‖T u v‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ :=
  ((T u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg v))

/-- A lower bound on the pure velocity block and an actual full operator
norm bound yield the explicit mixed quadratic lower bound, without
assuming symmetry or a Young-inequality witness. -/
theorem actual_block_quadratic_lower (T : HessianOperator (A := A)) (m B : ℝ)
    (hm : 0 < m) (_hB : 0 ≤ B) (hT : ‖T‖ ≤ B)
    (hvv : ∀ v : A, 2 * m * ‖v‖ ^ 2 ≤ T (0, v) (0, v)) :
    ∀ u v : A, m * ‖v‖ ^ 2 - (B + B ^ 2 / m) * ‖u‖ ^ 2 ≤ T (u, v) (u, v) := by
  intro u v
  let x : A × A := (u, 0)
  let y : A × A := (0, v)
  have hx : ‖x‖ = ‖u‖ := by simp only [x, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]
  have hy : ‖y‖ = ‖v‖ := by simp only [y, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
  have hl (p q : A × A) : -(B * ‖p‖ * ‖q‖) ≤ T p q := by
    have hb : ‖T p q‖ ≤ B * ‖p‖ * ‖q‖ := (norm_bilinear_le T p q).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT (norm_nonneg p)) (norm_nonneg q))
    exact (neg_le_neg hb).trans (by simpa only [Real.norm_eq_abs] using neg_abs_le (T p q))
  have hxx := hl x x
  have hxy := hl x y
  have hyx := hl y x
  rw [hx] at hxx
  rw [hx, hy] at hxy
  rw [hy, hx] at hyx
  have hdecomp : T (u, v) (u, v) = T x x + T x y + T y x + T y y := by
    have hxyadd : (u, v) = x + y := by dsimp [x, y]; simp
    rw [hxyadd]
    simp only [map_add, add_apply]
    ring
  have hsum : 2 * m * ‖v‖ ^ 2 - B * ‖u‖ ^ 2 - 2 * B * ‖u‖ * ‖v‖ ≤ T (u, v) (u, v) := by
    have h := hvv v
    change 2 * m * ‖v‖ ^ 2 ≤ T y y at h
    nlinarith
  have hyoung : 2 * B * ‖u‖ * ‖v‖ ≤ m * ‖v‖ ^ 2 + (B ^ 2 / m) * ‖u‖ ^ 2 := by
    have hsq := sq_nonneg (m * ‖v‖ - B * ‖u‖)
    have halg : m * (m * ‖v‖ ^ 2 + (B ^ 2 / m) * ‖u‖ ^ 2 - 2 * B * ‖u‖ * ‖v‖) = (m * ‖v‖ - B * ‖u‖) ^ 2 := by
      field_simp [hm.ne']
      ring
    have h : 0 ≤ m * (m * ‖v‖ ^ 2 + (B ^ 2 / m) * ‖u‖ ^ 2 - 2 * B * ‖u‖ * ‖v‖) := halg.symm ▸ hsq
    have hnonneg := (mul_nonneg_iff_of_pos_left hm).mp h
    linarith
  nlinarith

variable [FiniteDimensional ℝ A]

/-- Positive velocity quadratics of a continuous ACTUAL bilinear field
on an ACTUAL compact phase set have one uniform positive bound. Empty
unit spheres are handled by compact positivity, with NO Nontrivial input. -/
theorem compact_velocity_unit_lower (K : Set (A × A)) (hK : IsCompact K)
    (H : (A × A) → HessianOperator (A := A)) (hH : ContinuousOn H K)
    (hpos : ∀ z ∈ K, ∀ v : A, v ≠ 0 → 0 < H z (0, v) (0, v)) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ K, ∀ v : A, μ * ‖v‖ ^ 2 ≤ H z (0, v) (0, v) := by
  let S : Set A := sphere 0 1
  let f := fun p : (A × A) × A => H p.1 (0, p.2) (0, p.2)
  have hcH : ContinuousOn (fun p : (A × A) × A => H p.1) (K ×ˢ S) := hH.comp continuousOn_fst (fun _ hp => hp.1)
  have hcV : ContinuousOn (fun p : (A × A) × A => ((0 : A), p.2)) (K ×ˢ S) := continuousOn_const.prodMk continuousOn_snd
  have hcf : ContinuousOn f (K ×ˢ S) := (hcH.clm_apply hcV).clm_apply hcV
  obtain ⟨μ, hμ, hmin⟩ := (hK.prod (isCompact_sphere (0 : A) 1)).exists_forall_le' hcf (by
    intro p hp
    have hn : ‖p.2‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hp.2
    exact hpos p.1 hp.1 p.2 (by intro hz; rw [hz, norm_zero] at hn; exact zero_ne_one hn))
  refine ⟨μ, hμ, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    change μ * ‖(0 : A)‖ ^ 2 ≤ H z (0 : A × A) (0 : A × A)
    simp
  · let n := ‖v‖
    have hn : 0 < n := norm_pos_iff.mpr hv
    let u := n⁻¹ • v
    have hu : u ∈ S := by
      change u ∈ sphere (0 : A) 1
      rw [mem_sphere, dist_zero_right]
      change ‖n⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
      exact inv_mul_cancel₀ hn.ne'
    have h := hmin (z, u) ⟨hz, hu⟩
    have hscale : H z (0, u) (0, u) = n⁻¹ * n⁻¹ * H z (0, v) (0, v) := by
      have hp : ((0 : A), u) = n⁻¹ • ((0 : A), v) := by simp only [u, Prod.smul_mk, smul_zero]
      rw [hp]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    change μ ≤ H z (0, u) (0, u) at h
    rw [hscale] at h
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg n)
    have hid : n ^ 2 * (n⁻¹ * n⁻¹ * H z (0, v) (0, v)) = H z (0, v) (0, v) := by field_simp [hn.ne']
    rw [hid] at hmul
    change μ * n ^ 2 ≤ H z (0, v) (0, v)
    nlinarith

/-- Actual pointwise compact positivity + actual continuity, not a supplied
uniform tube, construct one true phase-tube Hessian lower estimate. -/
theorem compact_positive_velocity_uniform_tube (K : Set (A × A)) (hK : IsCompact K)
    (H : (A × A) → HessianOperator (A := A)) (hH : ∀ x ∈ K, ContinuousAt H x)
    (hpos : ∀ z ∈ K, ∀ v : A, v ≠ 0 → 0 < H z (0, v) (0, v)) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 ≤ C ∧ ∀ x ∈ K, ∀ z ∈ ball x δ, ∀ u v : A,
      m * ‖v‖ ^ 2 - C * ‖u‖ ^ 2 ≤ H z (u, v) (u, v) := by
  have hcont : ContinuousOn H K := fun x hx => (hH x hx).continuousWithinAt
  obtain ⟨μ, hμ, hmin⟩ := compact_velocity_unit_lower K hK H hcont hpos
  obtain ⟨B0, hB0⟩ := hK.exists_bound_of_continuousOn (f := H) (by exact hcont)
  have he : (0 : ℝ) < μ / 2 := half_pos hμ
  have hEnt : {p : HessianOperator (A := A) × HessianOperator (A := A) | dist p.1 p.2 < μ / 2} ∈ 𝓤 (HessianOperator (A := A)) := by
    exact Metric.dist_mem_uniformity (α := HessianOperator (A := A)) he
  have huni := hK.uniformContinuousAt_of_continuousAt H (by intro x hx; exact hH x hx) hEnt
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_uniformity_dist.mp huni
  let m := μ / 4
  let B := max 1 (B0 + μ / 2)
  have hm : 0 < m := by dsimp [m]; positivity
  have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  refine ⟨δ, m, B + B ^ 2 / m, hδ, hm, by positivity, ?_⟩
  intro x hx z hz u v
  have hd : ‖H z - H x‖ < μ / 2 := by
    have h := hclose (show dist x z < δ from by simpa only [mem_ball, dist_comm] using hz) hx
    change dist (H x) (H z) < μ / 2 at h
    rw [hessian_dist_eq_norm] at h
    exact h
  have hnorm : ‖H z‖ ≤ B := by
    have h := ContinuousLinearMap.opNorm_add_le (H z - H x) (H x)
    rw [sub_add_cancel] at h
    have hb := hB0 x hx
    have hB' : B0 + μ / 2 ≤ B := le_max_right _ _
    linarith
  apply actual_block_quadratic_lower (H z) m B hm hB hnorm ?_ u v
  intro w
  have hdiff := norm_bilinear_le (H z - H x) ((0 : A), w) ((0 : A), w)
  have hn : ‖((0 : A), w)‖ = ‖w‖ := by simp only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w)]
  rw [hn] at hdiff
  have hnormdiff : ‖(H z - H x) (0, w) (0, w)‖ ≤ (μ / 2) * ‖w‖ ^ 2 :=
    hdiff.trans (by nlinarith [norm_nonneg w])
  have hdiffval : H z (0, w) (0, w) - H x (0, w) (0, w) = (H z - H x) (0, w) (0, w) := by simp only [sub_apply]
  have hl : -‖(H z - H x) (0, w) (0, w)‖ ≤ (H z - H x) (0, w) (0, w) := by
    simpa only [Real.norm_eq_abs] using neg_abs_le ((H z - H x) (0, w) (0, w))
  have hp := hmin x hx w
  dsimp [m]
  nlinarith

#print axioms norm_bilinear_le
#print axioms actual_block_quadratic_lower
#print axioms compact_velocity_unit_lower
#print axioms compact_positive_velocity_uniform_tube
end CannasHarness.Variation.Ch19CompactPositiveHessianTube

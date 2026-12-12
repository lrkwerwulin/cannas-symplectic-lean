import CannasHarness.Chapter06RiemannianAffineVelocity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The true Riemannian length is preserved by both orientations of
affine time change. Endpoints can be pasted because length discards
only the measure-zero endpoints, not the smooth segments. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

/-- The measurable equivalence underlying the genuine affine change. -/
abbrev affineTimeHomeomorph {k : ℝ} (hk : k ≠ 0) (c : ℝ) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ k hk).trans (Homeomorph.addRight c)

theorem affineTime_map_volume {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    Measure.map (affineTime k c) volume = ENNReal.ofReal |k⁻¹| • volume := by
  change Measure.map ((·+c) ∘ (k*·)) volume = ENNReal.ofReal |k⁻¹| • volume
  rw [← Measure.map_map (measurable_add_const c) (measurable_const_mul k),
    Real.map_volume_mul_left hk,Measure.map_smul,map_add_right_eq_self]

theorem affineTime_preimage_uIcc {k a b : ℝ} (hk : k ≠ 0) (c : ℝ) (hab : a ≤ b) :
    affineTime k c ⁻¹' uIcc (affineTime k c a) (affineTime k c b) = Icc a b := by
  rcases lt_or_gt_of_ne hk with hn | hp
  · have hOrd : affineTime k c b ≤ affineTime k c a := by
      unfold affineTime
      exact add_le_add_left (mul_le_mul_of_nonpos_left hab hn.le) _
    ext t
    rw [mem_preimage,uIcc_comm,uIcc_of_le hOrd]
    simp only [mem_Icc,affineTime,add_le_add_iff_right,mul_le_mul_left_of_neg hn,and_comm]
  · have hOrd : affineTime k c a ≤ affineTime k c b := by
      unfold affineTime
      exact add_le_add_left (mul_le_mul_of_nonneg_left hab hp.le) _
    ext t
    rw [mem_preimage,uIcc_of_le hOrd]
    simp only [mem_Icc,affineTime,add_le_add_iff_right]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨le_of_not_gt (fun hu => (mul_lt_mul_of_pos_left hu hp).not_ge h₁),
        le_of_not_gt (fun hu => (mul_lt_mul_of_pos_left hu hp).not_ge h₂)⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le⟩

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- This change-of-variables theorem requires no measurability of a
competitor's speed: affine time change is a measurable equivalence. -/
theorem intrinsicELength_affineTime (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {k a b : ℝ} (hk : k ≠ 0) (c : ℝ) (hab : a ≤ b) :
    intrinsicELength G (γ ∘ affineTime k c) a b =
      intrinsicELength G γ (min (affineTime k c a) (affineTime k c b))
        (max (affineTime k c a) (affineTime k c b)) := by
  let f := affineTime k c
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (intrinsicSpeed G γ t)
  let T := uIcc (f a) (f b)
  have he : MeasurableEmbedding f := (affineTimeHomeomorph hk c).toMeasurableEquiv.measurableEmbedding
  have hP : f ⁻¹' T = Icc a b := affineTime_preimage_uIcc hk c hab
  have hh : Measure.map f (volume.restrict (Icc a b)) = ENNReal.ofReal |k⁻¹| • volume.restrict T := by
    rw [← hP,← he.restrict_map,affineTime_map_volume hk c,Measure.restrict_smul]
  have hCoeff : ENNReal.ofReal |k| * ENNReal.ofReal |k⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg k),← abs_mul,mul_inv_cancel₀ hk,abs_one,ENNReal.ofReal_one]
  unfold intrinsicELength
  change (∫⁻ t in Icc a b, ENNReal.ofReal (intrinsicSpeed G (γ ∘ f) t)) = ∫⁻ t in T, F t
  calc
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal |k| * F (f t) := by
      apply lintegral_congr
      intro t
      rw [intrinsicSpeed_affineTime G γ hk c t,ENNReal.ofReal_mul (abs_nonneg k)]
    _ = ENNReal.ofReal |k| * ∫⁻ t in Icc a b, F (f t) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal |k| * ∫⁻ t, F t ∂Measure.map f (volume.restrict (Icc a b)) := by
      rw [he.lintegral_map]
    _ = _ := by
      rw [hh,lintegral_smul_measure,smul_eq_mul,← mul_assoc,hCoeff,one_mul]

theorem intrinsicELength_congr_on_interval (G : SmoothRiemannianMetric E M) {γ η : ℝ → M}
    {a b : ℝ} (h : EqOn γ η (Icc a b)) :
    intrinsicELength G γ a b = intrinsicELength G η a b := by
  unfold intrinsicELength
  rw [← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have he : γ =ᶠ[𝓝 t] η := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs using h hs
  have hd := he.mfderiv_eq (I := IR) (I' := IE)
  change ENNReal.ofReal (intrinsicSpeed G γ t) = ENNReal.ofReal (intrinsicSpeed G η t)
  unfold intrinsicSpeed
  rw [hd,he.eq_of_nhds]

#print axioms affineTime_map_volume
#print axioms intrinsicELength_affineTime
#print axioms intrinsicELength_congr_on_interval
end CannasHarness.Smooth.Ch06RiemannianCoordinates

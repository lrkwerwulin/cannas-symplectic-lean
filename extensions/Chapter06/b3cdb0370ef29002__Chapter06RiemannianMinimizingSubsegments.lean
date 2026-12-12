import CannasHarness.Chapter06RiemannianNormalizedMinimizer

/-! A normalized shortest curve is a geodesic in the original length
sense: every subinterval is shortest for the unrestricted original
piecewise C¹ distance, not only for paths within a coordinate patch. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "T" => Icc (0:ℝ) 1

theorem original_subinterval_distance_le_length (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    (hγ : ContMDiffOn IR IE 1 γ T) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    originalPiecewiseEDist G (γ a) (γ b) ≤ intrinsicELength G γ a b := by
  rcases eq_or_lt_of_le hab with he | hlt
  · subst b
    simp
  let k := b-a
  have hk : 0 < k := sub_pos.mpr hlt
  let f := affineTime k a
  have h0 : f 0 = a := by simp [f,affineTime]
  have h1 : f 1 = b := by simp [f,affineTime,k]
  have hF : MapsTo f T T := by
    intro t ht
    change 0 ≤ k*t+a ∧ k*t+a ≤ 1
    have ht0 : 0 ≤ k*t := mul_nonneg hk.le ht.1
    have ht1 : k*t ≤ k*1 := mul_le_mul_of_nonneg_left ht.2 hk.le
    constructor <;> linarith [show k = b-a from rfl]
  let η := γ ∘ f
  have hs : ContMDiffOn IR IE 1 η T :=
    hγ.comp ((affineTime_smooth k a).of_le (by simp)).contMDiff.contMDiffOn hF
  have hL := intrinsicELength_affineTime G γ hk.ne' a zero_le_one
  have hL' : intrinsicELength G η 0 1 = intrinsicELength G γ a b := by
    change intrinsicELength G η 0 1 =
      intrinsicELength G γ (min (f 0) (f 1)) (max (f 0) (f 1)) at hL
    rwa [h0,h1,min_eq_left hab,max_eq_right hab] at hL
  exact sInf_le ⟨η,.segment zero_le_one hs,congrArg γ h0,congrArg γ h1,hL'.symm⟩

theorem OriginalNormalizedMinimizer.minimizes_every_subsegment
    {G : SmoothRiemannianMetric E M} {x y : M} {γ : ℝ → M}
    (h : OriginalNormalizedMinimizer G x y γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    intrinsicELength G γ a b = originalPiecewiseEDist G (γ a) (γ b) := by
  rcases h with ⟨hγ,h0,h1,⟨r,hv⟩,hMin⟩
  have h01 : intrinsicELength G γ 0 1 < (⊤ : ℝ≥0∞) := by
    rw [intrinsicELength_of_ae_constant_speed G γ zero_le_one ((ae_restrict_mem measurableSet_Ioo).mono hv)]
    exact ENNReal.ofReal_lt_top
  have h0a := original_subinterval_distance_le_length G γ hγ le_rfl ha (hab.trans hb)
  have hab' := original_subinterval_distance_le_length G γ hγ ha hab hb
  have hb1 := original_subinterval_distance_le_length G γ hγ (ha.trans hab) hb le_rfl
  have hH : intrinsicELength G γ 0 1 ≤ intrinsicELength G γ 0 a +
      originalPiecewiseEDist G (γ a) (γ b) + intrinsicELength G γ b 1 := by
    rw [hMin,←h0,←h1]
    exact (originalPiecewiseEDist_triangle G (γ 0) (γ b) (γ 1)).trans
      (add_le_add ((originalPiecewiseEDist_triangle G (γ 0) (γ a) (γ b)).trans
        (add_le_add h0a le_rfl)) hb1)
  have hh0 : intrinsicELength G γ 0 a ≠ (⊤ : ℝ≥0∞) :=
    ((intrinsicELength_mono G γ le_rfl (hab.trans hb)).trans_lt h01).ne
  have hh1 : intrinsicELength G γ b 1 ≠ (⊤ : ℝ≥0∞) :=
    ((intrinsicELength_mono G γ (ha.trans hab) le_rfl).trans_lt h01).ne
  rw [←intrinsicELength_add G γ (ha.trans hab) hb,←intrinsicELength_add G γ ha hab] at hH
  exact le_antisymm ((ENNReal.add_le_add_iff_left hh0).1 ((ENNReal.add_le_add_iff_right hh1).1 hH)) hab'

#print axioms original_subinterval_distance_le_length
#print axioms OriginalNormalizedMinimizer.minimizes_every_subsegment
end CannasHarness.Smooth.Ch06RiemannianCoordinates

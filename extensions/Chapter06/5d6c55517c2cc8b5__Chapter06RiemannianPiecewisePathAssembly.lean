import CannasHarness.Chapter06RiemannianAffineLength
import CannasHarness.Chapter06RiemannianPiecewiseDistance

/-! Finite piecewise-C¹ paths support actual forward and reverse affine
changes, and can be pasted with exactly additive length. No common
coordinate chart is required. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] in
theorem OriginalPiecewiseC1.congr {γ η : ℝ → M} {a b : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) (he : EqOn η γ (Icc a b)) :
    OriginalPiecewiseC1 (E := E) η a b := by
  induction h with
  | segment hab hγ => exact .segment hab (hγ.congr he)
  | @join a m b hL hR ihL ihR =>
    exact .join (ihL (he.mono (Icc_subset_Icc le_rfl hR.ordered)))
      (ihR (he.mono (Icc_subset_Icc hL.ordered le_rfl)))

theorem affineTimeInv_mono {k : ℝ} (h : 0 < k) (c : ℝ) : Monotone (affineTimeInv k c) :=
  fun _ _ hle => mul_le_mul_of_nonneg_left (sub_le_sub_right hle c) (inv_nonneg.mpr h.le)

theorem affineTimeInv_anti {k : ℝ} (h : k < 0) (c : ℝ) : Antitone (affineTimeInv k c) :=
  fun _ _ hle => mul_le_mul_of_nonpos_left (sub_le_sub_right hle c) (inv_nonpos.mpr h.le)

theorem affineTime_maps_inverse_interval {k a b : ℝ} (hk : k ≠ 0) (c : ℝ) (hab : a ≤ b) :
    MapsTo (affineTime k c)
      (uIcc (affineTimeInv k c a) (affineTimeInv k c b)) (Icc a b) := by
  let f := affineTime k c
  let e := affineTimeInv k c
  let s := min (e a) (e b)
  let t := max (e a) (e b)
  have hST : s ≤ t := min_le_max
  have hfE (u : ℝ) : f (e u) = u := affineTime_right_inv hk c u
  have hU : uIcc (f s) (f t) = Icc a b := by
    rcases le_total (e a) (e b) with h | h
    · change uIcc (f (min (e a) (e b))) (f (max (e a) (e b))) = Icc a b
      rw [min_eq_left h,max_eq_right h,hfE a,hfE b,uIcc_of_le hab]
    · change uIcc (f (min (e a) (e b))) (f (max (e a) (e b))) = Icc a b
      rw [min_eq_right h,max_eq_left h,hfE a,hfE b,uIcc_comm,uIcc_of_le hab]
  have hP := affineTime_preimage_uIcc hk c hST
  change f ⁻¹' uIcc (f s) (f t) = Icc s t at hP
  rw [hU] at hP
  change MapsTo f (Icc s t) (Icc a b)
  exact hP.ge

omit [IsManifold IE ∞ M] in
theorem OriginalPiecewiseC1.comp_affineTime {γ : ℝ → M} {a b k : ℝ}
    (h : OriginalPiecewiseC1 (E := E) γ a b) (hk : k ≠ 0) (c : ℝ) :
    OriginalPiecewiseC1 (E := E) (γ ∘ affineTime k c)
      (min (affineTimeInv k c a) (affineTimeInv k c b))
      (max (affineTimeInv k c a) (affineTimeInv k c b)) := by
  let f := affineTime k c
  let e := affineTimeInv k c
  have hF : ContMDiff IR IR 1 f := ((affineTime_smooth k c).of_le (by simp)).contMDiff
  induction h with
  | segment hab hγ =>
    exact .segment min_le_max
      (hγ.comp hF.contMDiffOn (affineTime_maps_inverse_interval hk c hab))
  | @join a m b hL hR ihL ihR =>
    rcases lt_or_gt_of_ne hk with hn | hp
    · have hAm : e m ≤ e a := affineTimeInv_anti hn c hL.ordered
      have hMb : e b ≤ e m := affineTimeInv_anti hn c hR.ordered
      have hAb : e b ≤ e a := hMb.trans hAm
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e a) (e m)) (max (e a) (e m)) at ihL
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e m) (e b)) (max (e m) (e b)) at ihR
      rw [min_eq_right hAm,max_eq_left hAm] at ihL
      rw [min_eq_right hMb,max_eq_left hMb] at ihR
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e a) (e b)) (max (e a) (e b))
      rw [min_eq_right hAb,max_eq_left hAb]
      exact .join ihR ihL
    · have hAm : e a ≤ e m := affineTimeInv_mono hp c hL.ordered
      have hMb : e m ≤ e b := affineTimeInv_mono hp c hR.ordered
      have hAb : e a ≤ e b := hAm.trans hMb
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e a) (e m)) (max (e a) (e m)) at ihL
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e m) (e b)) (max (e m) (e b)) at ihR
      rw [min_eq_left hAm,max_eq_right hAm] at ihL
      rw [min_eq_left hMb,max_eq_right hMb] at ihR
      change OriginalPiecewiseC1 (E := E) (γ ∘ f) (min (e a) (e b)) (max (e a) (e b))
      rw [min_eq_left hAb,max_eq_right hAb]
      exact .join ihL ihR

open Classical in
def pasteUnitPaths (γ η : ℝ → M) (t : ℝ) : M :=
  if t ≤ 1/2 then γ (affineTime 2 0 t) else η (affineTime 2 (-1) t)

omit [IsManifold IE ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pasteUnitPaths_eq_left (γ η : ℝ → M) :
    EqOn (pasteUnitPaths γ η) (γ ∘ affineTime 2 0) (Icc (0:ℝ) (1/2)) := by
  intro t ht
  exact if_pos ht.2

omit [IsManifold IE ∞ M] [ChartedSpace E M] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem pasteUnitPaths_eq_right (γ η : ℝ → M) (hmid : γ 1 = η 0) :
    EqOn (pasteUnitPaths γ η) (η ∘ affineTime 2 (-1)) (Icc (1/2:ℝ) 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with he | he
  · subst t
    simpa [pasteUnitPaths,affineTime] using hmid
  · exact if_neg he.not_ge

omit [IsManifold IE ∞ M] in
theorem piecewiseC1_pasteUnitPaths {γ η : ℝ → M}
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1) (hη : OriginalPiecewiseC1 (E := E) η 0 1)
    (hm : γ 1 = η 0) :
    OriginalPiecewiseC1 (E := E) (pasteUnitPaths γ η) 0 1 := by
  have hL : OriginalPiecewiseC1 (E := E) (γ ∘ affineTime 2 0) 0 (1/2) := by
    convert hγ.comp_affineTime (show (2:ℝ) ≠ 0 by norm_num) 0 using 1 <;> norm_num [affineTimeInv]
  have hR : OriginalPiecewiseC1 (E := E) (η ∘ affineTime 2 (-1)) (1/2) 1 := by
    convert hη.comp_affineTime (show (2:ℝ) ≠ 0 by norm_num) (-1) using 1 <;> norm_num [affineTimeInv]
  exact .join (hL.congr (pasteUnitPaths_eq_left γ η)) (hR.congr (pasteUnitPaths_eq_right γ η hm))

/-- The actual concatenated manifold curve has the sum of the actual
lengths, with no assumptions that the paths are shortest or stay in
the same chart. -/
theorem intrinsicELength_pasteUnitPaths (G : SmoothRiemannianMetric E M)
    {γ η : ℝ → M} (hm : γ 1 = η 0) :
    intrinsicELength G (pasteUnitPaths γ η) 0 1 =
      intrinsicELength G γ 0 1 + intrinsicELength G η 0 1 := by
  rw [← intrinsicELength_add G (pasteUnitPaths γ η) (b := 1/2) (by norm_num) (by norm_num),
    intrinsicELength_congr_on_interval G (pasteUnitPaths_eq_left γ η),
    intrinsicELength_congr_on_interval G (pasteUnitPaths_eq_right γ η hm),
    intrinsicELength_affineTime G γ (show (2:ℝ) ≠ 0 by norm_num) 0 (by norm_num),
    intrinsicELength_affineTime G η (show (2:ℝ) ≠ 0 by norm_num) (-1) (by norm_num)]
  norm_num [affineTime]

omit [IsManifold IE ∞ M] in
theorem piecewiseC1_reverseUnitPath {γ : ℝ → M}
    (hγ : OriginalPiecewiseC1 (E := E) γ 0 1) :
    OriginalPiecewiseC1 (E := E) (γ ∘ affineTime (-1) 1) 0 1 := by
  convert hγ.comp_affineTime (show (-1:ℝ) ≠ 0 by norm_num) 1 using 1 <;> norm_num [affineTimeInv]

theorem intrinsicELength_reverseUnitPath (G : SmoothRiemannianMetric E M) (γ : ℝ → M) :
    intrinsicELength G (γ ∘ affineTime (-1) 1) 0 1 = intrinsicELength G γ 0 1 := by
  rw [intrinsicELength_affineTime G γ (show (-1:ℝ) ≠ 0 by norm_num) 1 zero_le_one]
  norm_num [affineTime]

#print axioms OriginalPiecewiseC1.comp_affineTime
#print axioms piecewiseC1_pasteUnitPaths
#print axioms intrinsicELength_pasteUnitPaths
#print axioms piecewiseC1_reverseUnitPath
#print axioms intrinsicELength_reverseUnitPath
end CannasHarness.Smooth.Ch06RiemannianCoordinates

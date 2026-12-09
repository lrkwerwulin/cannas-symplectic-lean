import CannasHarness.CodexAIGCUnnumbered29ActiveFacets
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set
variable {d n : ℕ}

theorem ch29Continuous_ambientMoment (bounds : Fin d → ℝ) :
    Continuous (ambientMoment bounds) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun z : Fin d → ℂ ↦ bounds i - Real.pi * ‖z i‖ ^ 2)
  exact continuous_const.sub (continuous_const.mul ((continuous_apply i).norm.pow 2))

theorem ch29Continuous_dualProjection (v : Fin d → Fin n → ℤ) :
    Continuous (dualProjection v) := by
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun x : Fin n → ℝ ↦ ∑ j : Fin n, x j * (v i j : ℝ))
  exact continuous_finset_sum _ fun j _ ↦ (continuous_apply j).mul continuous_const

/-- The actual moment map takes compact-preimages to compact sets. -/
theorem ch29IsCompact_preimage_ambientMoment (bounds : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsCompact (ambientMoment bounds ⁻¹' K) := by
  classical
  have hClosed : IsClosed (ambientMoment bounds ⁻¹' K) :=
    hK.isClosed.preimage (ch29Continuous_ambientMoment bounds)
  have hcoord (i : Fin d) : ∃ C : ℝ, ∀ y ∈ K, (bounds i - y i) / Real.pi ≤ C := by
    let f : (Fin d → ℝ) → ℝ := fun y ↦ (bounds i - y i) / Real.pi
    have hf : Continuous f := (continuous_const.sub (continuous_apply i)).div_const _
    obtain ⟨C,hC⟩ := (hK.image hf).isBounded.exists_norm_le
    exact ⟨C, fun y hy ↦ (le_abs_self (f y)).trans (hC (f y) ⟨y,hy,rfl⟩)⟩
  choose C hC using hcoord
  let A : Set (Fin d → ℂ) :=
    pi univ (fun i ↦ Metric.closedBall (0 : ℂ) (Real.sqrt (max 0 (C i))))
  have hA : IsCompact A := by
    simpa [A, Set.pi] using (isCompact_pi_infinite (X := fun _ : Fin d ↦ ℂ)
      (fun i ↦ isCompact_closedBall (0 : ℂ) (Real.sqrt (max 0 (C i)))))
  apply hA.of_isClosed_subset hClosed
  intro z hz
  change z ∈ Set.pi Set.univ (fun i : Fin d ↦ Metric.closedBall (0 : ℂ) (Real.sqrt (max 0 (C i))))
  rw [Set.mem_pi]
  intro i _
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
  have hi := hC i (ambientMoment bounds z) hz
  change (bounds i - (bounds i - Real.pi * ‖z i‖ ^ 2)) / Real.pi ≤ C i at hi
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ Real.pi_ne_zero] at hi
  exact hi.trans (le_max_right _ _)

/-- The entire zero level is the inverse image of the projected polytope. -/
theorem ch29ZeroLevel_eq_preimage (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    zeroLevel v bounds = ambientMoment bounds ⁻¹' (dualProjection v '' halfspacePolytope v bounds) := by
  ext z
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x, ?_, hx⟩
    intro i
    change dualProjection v x i ≤ bounds i
    rw [congrFun hx i]
    change bounds i - Real.pi * ‖z i‖ ^ 2 ≤ bounds i
    exact sub_le_self _ (by positivity)
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

/-- Compactness assertion in Proposition 29.1, for the actual zero level. -/
theorem ch29IsCompact_zeroLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hK : IsCompact (halfspacePolytope v bounds)) : IsCompact (zeroLevel v bounds) := by
  rw [ch29ZeroLevel_eq_preimage]
  exact ch29IsCompact_preimage_ambientMoment bounds
    (hK.image (ch29Continuous_dualProjection v))


/-- Lemma 29.2: the image of the actual zero level is the projected polytope. -/
theorem ch29AmbientMoment_image_zeroLevel (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) :
    ambientMoment bounds '' zeroLevel v bounds = dualProjection v '' halfspacePolytope v bounds := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [ch29ZeroLevel_eq_preimage] at hz
    exact hz
  · rintro ⟨x,hx,rfl⟩
    let r (i : Fin d) := Real.sqrt ((bounds i - dualProjection v x i) / Real.pi)
    let z (i : Fin d) : ℂ := (r i : ℂ)
    have h (i : Fin d) : 0 ≤ (bounds i - dualProjection v x i) / Real.pi :=
      div_nonneg (sub_nonneg.mpr (hx i)) Real.pi_pos.le
    have hz : ambientMoment bounds z = dualProjection v x := by
      funext i
      change bounds i - Real.pi * ‖(r i : ℂ)‖ ^ 2 = dualProjection v x i
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sq_sqrt (h i), mul_comm Real.pi,
        div_mul_cancel₀ _ Real.pi_ne_zero, sub_sub_cancel]
    exact ⟨z, ⟨x,hz.symm⟩, hz⟩

/-- Proposition 29.1, both assertions on the same actual zero level. -/
theorem ch29CompactFreeLevel_of_delzant
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    IsCompact (zeroLevel v bounds) ∧
      ∀ z ∈ zeroLevel v bounds, ∀ a : Fin d → Circle,
        torusProjection v a = 1 → diagonalAction a z = z → a = 1 := by
  have hK : IsCompact (halfspacePolytope v bounds) := by
    obtain ⟨s,_,hs⟩ := hD.1
    rw [hs]
    exact s.finite_toSet.isCompact_convexHull ℝ
  exact ⟨ch29IsCompact_zeroLevel v bounds hK, ch29FreeLevel_of_delzant v bounds hD hF⟩

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch29IsCompact_preimage_ambientMoment
#print axioms CannasHarness.Delzant.ch29ZeroLevel_eq_preimage
#print axioms CannasHarness.Delzant.ch29IsCompact_zeroLevel
#print axioms CannasHarness.Delzant.ch29AmbientMoment_image_zeroLevel
#print axioms CannasHarness.Delzant.ch29CompactFreeLevel_of_delzant

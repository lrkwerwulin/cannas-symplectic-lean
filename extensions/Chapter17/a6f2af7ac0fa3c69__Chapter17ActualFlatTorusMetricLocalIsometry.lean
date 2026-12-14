import CannasHarness.Chapter17ActualFlatTorusHilbertQuotient

/-! The actual covering projection is a metric isometry on each sufficiently
small Euclidean ball. A quantitative lattice gap uses the arbitrary real
mark and makes the proof independent of orthogonality of its lattice basis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Function Metric

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}
attribute [local instance] flatTorusHilbertPeriods_closed

def flatTorusHilbertMark (L : FlatTorusMark n) :
    FlatTorusHilbert n →L[ℝ] FlatTorusRealPlane n :=
  L.toContinuousLinearMap.comp (flatTorusHilbertReadout n).toContinuousLinearMap

def flatTorusLatticeGap (L : FlatTorusMark n) : ℝ :=
  (‖flatTorusHilbertMark L‖+1)⁻¹

theorem flatTorusLatticeGap_pos (L : FlatTorusMark n) :
    0 < flatTorusLatticeGap L :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one)

theorem flatTorusHilbertPeriods_norm_ge_gap (L : FlatTorusMark n)
    (v : FlatTorusHilbert n) (hv : v ∈ flatTorusHilbertPeriods L) (hv0 : v ≠ 0) :
    flatTorusLatticeGap L ≤ ‖v‖ := by
  let f := flatTorusHilbertMark L
  obtain ⟨k,hk⟩ := (flatTorusLattice_membership_iff L _).1
    ((flatTorusHilbertPeriods_mem L v).1 hv)
  have hne : ∃ j, k j ≠ 0 := by
    by_contra! hz
    apply hv0
    apply (flatTorusHilbertReadout n).injective
    apply L.injective
    funext j
    rw [hk j,hz j]
    simp
  obtain ⟨j,hj⟩ := hne
  have hk1 : (1:ℝ) ≤ |((k j:ℤ):ℝ)| := by
    rcases lt_or_gt_of_ne hj with h | h
    · have h' : (k j:ℤ) ≤ -1 := by omega
      have h'' : ((k j:ℤ):ℝ) ≤ -1 := by exact_mod_cast h'
      exact (show (1:ℝ) ≤ -((k j:ℤ):ℝ) by linarith).trans (neg_le_abs _)
    · have h' : (1:ℤ) ≤ k j := by omega
      have h'' : (1:ℝ) ≤ ((k j:ℤ):ℝ) := by exact_mod_cast h'
      exact h''.trans (le_abs_self _)
  have hf1 : (1:ℝ) ≤ ‖f v‖ := by
    have h : ‖f v j‖ ≤ ‖f v‖ := norm_le_pi_norm (f v) j
    have hkj : f v j = (k j:ℝ) := hk j
    rw [hkj,Real.norm_eq_abs] at h
    exact hk1.trans h
  have hb : (1:ℝ) ≤ (‖f‖+1)*‖v‖ :=
    hf1.trans ((f.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have hf : 0 < ‖f‖+1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  change (‖f‖+1)⁻¹ ≤ ‖v‖
  rw [← one_div]
  exact (div_le_iff₀ hf).2 (by simpa only [mul_comm] using hb)

theorem flatTorusHilbert_norm_eq_on_half_gap (L : FlatTorusMark n)
    (v : FlatTorusHilbert n) (hv : 2*‖v‖ ≤ flatTorusLatticeGap L) :
    ‖flatTorusHilbertProjection L v‖ = ‖v‖ := by
  apply le_antisymm
  · exact QuotientAddGroup.norm_mk_le_norm
  · apply QuotientAddGroup.le_norm_iff.2
    intro w hw
    by_cases he : w = v
    · simp [he]
    have hwv : w-v ∈ flatTorusHilbertPeriods L := QuotientAddGroup.eq_iff_sub_mem.1 hw
    have hh : flatTorusLatticeGap L ≤ ‖w-v‖ :=
      flatTorusHilbertPeriods_norm_ge_gap L (w-v) hwv (sub_ne_zero.mpr he)
    have htri := norm_sub_le w v
    linarith

def flatTorusHilbertOriginalProjection (L : FlatTorusMark n) (z : FlatTorusHilbert n) :
    ActualFlatComplexTorus L :=
  flatTorusProjection L (flatTorusHilbertReadout n z)

theorem flatTorusHilbertOriginalProjection_model (L : FlatTorusMark n) (z : FlatTorusHilbert n) :
    flatTorusHilbertModel L (flatTorusHilbertOriginalProjection L z) =
      flatTorusHilbertProjection L z := by
  rw [flatTorusHilbertOriginalProjection,flatTorusHilbertModel_projection,
    ContinuousLinearEquiv.symm_apply_apply]

theorem flatTorusHilbertOriginalProjection_dist (L : FlatTorusMark n)
    (x y : FlatTorusHilbert n) :
    flatTorusQuotientDist L (flatTorusHilbertOriginalProjection L x) (flatTorusHilbertOriginalProjection L y) =
      ‖flatTorusHilbertProjection L (x-y)‖ := by
  rw [flatTorusQuotientMetric_distance,flatTorusHilbertOriginalProjection_model,
    flatTorusHilbertOriginalProjection_model,dist_eq_norm,map_sub]

theorem flatTorusHilbertOriginalProjection_short_dist (L : FlatTorusMark n)
    (x y : FlatTorusHilbert n) (hxy : 2*dist x y ≤ flatTorusLatticeGap L) :
    flatTorusQuotientDist L (flatTorusHilbertOriginalProjection L x) (flatTorusHilbertOriginalProjection L y) =
      dist x y := by
  rw [dist_eq_norm] at hxy
  rw [flatTorusHilbertOriginalProjection_dist,flatTorusHilbert_norm_eq_on_half_gap L _ hxy,
    dist_eq_norm]

def flatTorusMetricBallRadius (L : FlatTorusMark n) : ℝ :=
  flatTorusLatticeGap L / 4

theorem flatTorusMetricBallRadius_pos (L : FlatTorusMark n) :
    0 < flatTorusMetricBallRadius L :=
  div_pos (flatTorusLatticeGap_pos L) (by norm_num)

theorem flatTorusHilbertOriginalProjection_isometry_ball (L : FlatTorusMark n)
    (a : FlatTorusHilbert n) :
    @Isometry (ball a (flatTorusMetricBallRadius L)) (ActualFlatComplexTorus L)
      inferInstance (flatTorusQuotientMetric L).toPseudoEMetricSpace
      (fun x => flatTorusHilbertOriginalProjection L x) := by
  apply (@isometry_iff_dist_eq (ball a (flatTorusMetricBallRadius L)) (ActualFlatComplexTorus L)
    inferInstance (flatTorusQuotientMetric L).toPseudoMetricSpace _).2
  intro x y
  change flatTorusQuotientDist L (flatTorusHilbertOriginalProjection L x.1)
    (flatTorusHilbertOriginalProjection L y.1)
    = dist x.1 y.1
  apply flatTorusHilbertOriginalProjection_short_dist
  have hx : dist x.1 a < flatTorusLatticeGap L / 4 := x.2
  have hy : dist y.1 a < flatTorusLatticeGap L / 4 := y.2
  have ht := dist_triangle_right x.1 y.1 a
  linarith

theorem flatTorusHilbertOriginalProjection_ball_image (L : FlatTorusMark n)
    (a : FlatTorusHilbert n) (r : ℝ) :
    flatTorusHilbertOriginalProjection L '' ball a r
      = flatTorusQuotientBall L (flatTorusHilbertOriginalProjection L a) r := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    change dist x a < r at hx
    change flatTorusQuotientDist L (flatTorusHilbertOriginalProjection L x) (flatTorusHilbertOriginalProjection L a) < r
    rw [flatTorusHilbertOriginalProjection_dist]
    exact QuotientAddGroup.norm_mk_le_norm.trans_lt (by simpa [dist_eq_norm] using hx)
  · intro hp
    change flatTorusQuotientDist L p (flatTorusHilbertOriginalProjection L a) < r at hp
    rw [flatTorusQuotientMetric_distance,flatTorusHilbertOriginalProjection_model,dist_eq_norm] at hp
    obtain ⟨v,hv,hnorm⟩ := QuotientAddGroup.norm_lt_iff.1 hp
    use v+a
    constructor
    · change dist (v+a) a < r
      simpa [dist_eq_norm] using hnorm
    · apply (flatTorusHilbertModel L).injective
      rw [flatTorusHilbertOriginalProjection_model,map_add]
      exact (sub_eq_iff_eq_add).1 hv.symm |>.symm

#print axioms flatTorusLatticeGap_pos
#print axioms flatTorusHilbertPeriods_norm_ge_gap
#print axioms flatTorusHilbert_norm_eq_on_half_gap
#print axioms flatTorusHilbertOriginalProjection_dist
#print axioms flatTorusHilbertOriginalProjection_short_dist
#print axioms flatTorusMetricBallRadius_pos
#print axioms flatTorusHilbertOriginalProjection_isometry_ball
#print axioms flatTorusHilbertOriginalProjection_ball_image

end CannasHarness.Ch17ActualFlatComplexTorus

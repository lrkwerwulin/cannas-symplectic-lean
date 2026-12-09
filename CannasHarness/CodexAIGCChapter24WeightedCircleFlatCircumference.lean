import CannasHarness.CodexAIGCChapter24WeightedCircleFlatQuotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! Cannas §24.5, PDF 158 / printed 150, block b005.
The chosen flat cyclic quotient has circumference computed using the supremum
of actual metric polygon lengths, not an integral-of-speed definition. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter
open scoped Real Topology BigOperators

namespace CannasHarness.Smooth.Ch24WeightedCircle

def flatNorthArc (k : ℕ) [NeZero k] (ξ : ℝ) (w : SliceDisk ξ)
    (θ : ℝ) : CyclicDiskQuotient k ξ :=
  Quotient.mk _ (rotateSliceDisk ξ θ w)

private theorem rotateSliceDisk_zero (ξ : ℝ) (w : SliceDisk ξ) :
    rotateSliceDisk ξ 0 w = w := by
  apply Subtype.ext
  change (Circle.exp 0 : ℂ) * w.val = _
  rw [Circle.exp_zero, Circle.coe_one, one_mul]

private theorem rotateSliceDisk_assoc (ξ a b : ℝ) (w : SliceDisk ξ) :
    rotateSliceDisk ξ a (rotateSliceDisk ξ b w) = rotateSliceDisk ξ (a + b) w := by
  apply Subtype.ext
  change (Circle.exp a : ℂ) * ((Circle.exp b : ℂ) * w.val) =
    (Circle.exp (a+b) : ℂ) * w.val
  rw [Circle.exp_add, Circle.coe_mul, mul_assoc]

private theorem rotateSliceDisk_isometric (ξ a : ℝ) (x y : SliceDisk ξ) :
    dist (rotateSliceDisk ξ a x) (rotateSliceDisk ξ a y) = dist x y := by
  change dist ((Circle.exp a : ℂ) * x.val) ((Circle.exp a : ℂ) * y.val) =
    dist x.val y.val
  rw [dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul, ← dist_eq_norm]

private theorem rotateSliceDisk_commutes (k : ℕ) [NeZero k] (ξ a : ℝ)
    (g : Multiplicative (ZMod k)) (w : SliceDisk ξ) :
    g • rotateSliceDisk ξ a w = rotateSliceDisk ξ a (g • w) := by
  apply Subtype.ext
  change ((cyclicRootEquiv k g).val : ℂ) * ((Circle.exp a : ℂ) * w.val) =
    (Circle.exp a : ℂ) * (((cyclicRootEquiv k g).val : ℂ) * w.val)
  rw [← mul_assoc, ← mul_assoc, mul_comm ((cyclicRootEquiv k g).val : ℂ)]

theorem flatNorthArc_dist_shift (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (s t : ℝ) :
    northFlatDist k ξ (flatNorthArc k ξ w s) (flatNorthArc k ξ w t) =
      northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w (t - s)) := by
  have h : rotateSliceDisk ξ s (rotateSliceDisk ξ (t - s) w) = rotateSliceDisk ξ t w := by
    rw [rotateSliceDisk_assoc, add_comm s, sub_add_cancel]
  unfold flatNorthArc
  rw [northFlatDist_mk, northFlatDist_mk]
  congr 1
  funext g
  rw [← h, rotateSliceDisk_commutes k, rotateSliceDisk_isometric]

theorem flatNorthArc_short_chord (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) (s : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ),
      northFlatDist k ξ (flatNorthArc k ξ w s) (flatNorthArc k ξ w (s + h)) =
        ‖w.val‖ * ‖2 * Real.sin (h / 2)‖ := by
  filter_upwards [northFlatDist_local_chord k ξ w hw] with t ht
  rw [flatNorthArc_dist_shift, add_comm s, add_sub_cancel_right]
  exact ht

theorem flatNorthArc_period_iff (k : ℕ) [NeZero k] (hk : 2 ≤ k) (ξ : ℝ) (hξ : ξ < 0)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) (s t : ℝ) :
    flatNorthArc k ξ w t = flatNorthArc k ξ w s ↔
      ∃ j : ℤ, t - s = (j : ℝ) * (2 * π / (k : ℝ)) := by
  letI := flatCyclicQuotientMetric k ξ
  have h : northFlatDist k ξ (flatNorthArc k ξ w s) (flatNorthArc k ξ w t) = 0 ↔
      flatNorthArc k ξ w t = flatNorthArc k ξ w s :=
    dist_eq_zero.trans eq_comm
  rw [← h, flatNorthArc_dist_shift]
  unfold flatNorthArc
  rw [northFlatDist_zero_iff]
  have hp := northChart_angle_recurrence k hk ξ hξ w hw (t-s)
  rw [(rootDiskHomeomorphOrbitOpen k hk ξ hξ).injective.eq_iff, Quotient.eq] at hp
  exact ⟨fun h => hp.mp ((MulAction.orbitRel (circleRoots k) (SliceDisk ξ)).iseqv.symm h),
    fun h => (MulAction.orbitRel (circleRoots k) (SliceDisk ξ)).iseqv.symm (hp.mpr h)⟩

theorem flatNorthArc_fundamental_period (k : ℕ) [NeZero k] (hk : 2 ≤ k) (ξ : ℝ)
    (hξ : ξ < 0) (w : SliceDisk ξ) (hw : w.val ≠ 0) (s : ℝ) :
    IsLeast {h : ℝ | 0 < h ∧ flatNorthArc k ξ w (s+h) = flatNorthArc k ξ w s}
      (2 * π / (k : ℝ)) := by
  have hpos : 0 < 2 * π / (k : ℝ) := by positivity
  constructor
  · refine ⟨hpos, (flatNorthArc_period_iff k hk ξ hξ w hw s _).mpr ⟨1,?_⟩⟩
    ring
  · intro h hh
    obtain ⟨m,hm⟩ := (flatNorthArc_period_iff k hk ξ hξ w hw s _).mp hh.2
    have he : h = (m : ℝ) * (2 * π / (k : ℝ)) := by linarith
    have hmpos : (0 : ℝ) < m := pos_of_mul_pos_left (he ▸ hh.1) hpos.le
    have him : (1 : ℤ) ≤ m := by exact_mod_cast hmpos
    rw [he]
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ m by exact_mod_cast him) hpos.le

theorem flatNorthArc_dist_le (k : ℕ) [NeZero k] (ξ : ℝ) (w : SliceDisk ξ)
    (s t : ℝ) :
    northFlatDist k ξ (flatNorthArc k ξ w s) (flatNorthArc k ξ w t) ≤
      ‖w.val‖ * |t - s| := by
  rw [flatNorthArc_dist_shift]
  change northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ (rotateSliceDisk ξ (t-s) w)) ≤ _
  rw [northFlatDist_angular_chord]
  apply le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Multiplicative (ZMod k))))
  have hz : cyclicRepresentativeAngle k (1 : Multiplicative (ZMod k)) = 0 := by
    simp [cyclicRepresentativeAngle]
  rw [hz, zero_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := Real.abs_sin_le_abs (x := (t - s) / 2)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
  linarith

/-- All sums of distances along finite weakly increasing lists of vertices
in the given interval. Lists may omit endpoints, which leaves their
supremum unchanged by the metric triangle inequality. -/
def flatNorthArcPartitionLengths (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (T : ℝ) : Set ℝ :=
  {L | ∃ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Set.Iic n) ∧
    (∀ i ≤ n, u i ∈ Set.Icc 0 T) ∧
    L = ∑ i ∈ Finset.range n,
      northFlatDist k ξ (flatNorthArc k ξ w (u i)) (flatNorthArc k ξ w (u (i+1)))}

/-- Metric variation: supremum of actual finite polygonal sums. -/
def flatNorthArcLength (k : ℕ) [NeZero k] (ξ : ℝ) (w : SliceDisk ξ) (T : ℝ) : ℝ :=
  sSup (flatNorthArcPartitionLengths k ξ w T)

private theorem partitionLength_bound (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (T : ℝ) :
    ∀ L ∈ flatNorthArcPartitionLengths k ξ w T, L ≤ ‖w.val‖ * T := by
  rintro L ⟨n,u,hm,hu,rfl⟩
  calc
    _ ≤ ∑ i ∈ Finset.range n, ‖w.val‖ * (u (i+1) - u i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hmono := hm (Set.mem_Iic.mpr (Nat.le_of_succ_le hi'))
        (Set.mem_Iic.mpr hi') (Nat.le_succ i)
      exact (flatNorthArc_dist_le k ξ w (u i) (u (i+1))).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr hmono)])
    _ = ‖w.val‖ * (u n - u 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ ‖w.val‖ * T := mul_le_mul_of_nonneg_left
      (by linarith [(hu n le_rfl).2, (hu 0 (Nat.zero_le n)).1]) (norm_nonneg _)

private theorem partitionLength_nonempty (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) {T : ℝ} (hT : 0 ≤ T) :
    (flatNorthArcPartitionLengths k ξ w T).Nonempty := by
  refine ⟨0, 0, (fun _ => 0), ?_, ?_, ?_⟩
  · intro i hi j hj e
    exact le_rfl
  · intro i hi
    exact ⟨le_rfl, hT⟩
  · simp

private theorem equalMesh_partition_mem (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (n+1 : ℕ) * northFlatDist k ξ (Quotient.mk _ w)
        (flatNorthArc k ξ w (T / ((n+1 : ℕ) : ℝ))) ∈
      flatNorthArcPartitionLengths k ξ w T := by
  let N : ℕ := n + 1
  let d : ℝ := T / (N : ℝ)
  have hN : (0 : ℝ) < N := by dsimp [N]; positivity
  have hd : 0 < d := div_pos hT hN
  refine ⟨N, fun i => (i : ℝ) * d, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hd.le
  · intro i hi
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hd.le, ?_⟩
    calc
      (i : ℝ) * d ≤ (N : ℝ) * d := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hd.le
      _ = T := by dsimp only [d]; rw [mul_div_cancel₀ _ hN.ne']
  · change (N : ℝ) * northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w d) =
      ∑ i ∈ Finset.range N, northFlatDist k ξ (flatNorthArc k ξ w ((i : ℝ) * d))
        (flatNorthArc k ξ w (((i+1 : ℕ) : ℝ) * d))
    rw [show (∑ i ∈ Finset.range N, northFlatDist k ξ (flatNorthArc k ξ w ((i : ℝ) * d))
        (flatNorthArc k ξ w (((i+1 : ℕ) : ℝ) * d))) =
        ∑ _i ∈ Finset.range N, northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w d) by
      apply Finset.sum_congr rfl
      intro i _
      rw [flatNorthArc_dist_shift, show (((i+1 : ℕ) : ℝ) * d) - (i : ℝ) * d = d by
        push_cast
        ring]]
    simp [nsmul_eq_mul]

theorem flatNorthArcLength_eq (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) {T : ℝ} (hT : 0 < T) :
    flatNorthArcLength k ξ w T = ‖w.val‖ * T := by
  have hB : BddAbove (flatNorthArcPartitionLengths k ξ w T) :=
    ⟨_, partitionLength_bound k ξ w T⟩
  apply le_antisymm
  · exact csSup_le (partitionLength_nonempty k ξ w hT.le) (partitionLength_bound k ξ w T)
  · let d : ℕ → ℝ := fun n => T / ((n+1 : ℕ) : ℝ)
    have dpos (n : ℕ) : 0 < d n := by dsimp [d]; positivity
    have hdLim : Tendsto d atTop (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, Eventually.of_forall (fun n => (dpos n).ne')⟩
      exact (tendsto_const_div_atTop_nhds_zero_nat T).comp (tendsto_add_atTop_nat 1)
    have hh := ((northFlatDist_angular_speed k ξ w hw).comp hdLim).const_mul T
    rw [mul_comm T] at hh
    apply le_of_tendsto hh
    apply Eventually.of_forall
    intro n
    change T * (northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w (d n)) / ‖d n‖) ≤ _
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (dpos n), show
      T * (northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w (d n)) / d n) =
        ((n+1 : ℕ) : ℝ) * northFlatDist k ξ (Quotient.mk _ w) (flatNorthArc k ξ w (d n)) by
      rw [← mul_div_assoc, div_eq_iff (dpos n).ne']
      dsimp only [d]
      field_simp]
    exact le_csSup hB (equalMesh_partition_mem k ξ w hT n)

theorem flatNorthArc_circumference (k : ℕ) [NeZero k] (ξ : ℝ)
    (w : SliceDisk ξ) (hw : w.val ≠ 0) :
    flatNorthArcLength k ξ w (2 * π / (k : ℝ)) =
      ‖w.val‖ * (2 * π / (k : ℝ)) :=
  flatNorthArcLength_eq k ξ w hw (div_pos (by positivity)
    (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne k))))

theorem flatNorthArc_circumference_div_vertex_dist (k : ℕ) [NeZero k] (ξ : ℝ)
    (w o : SliceDisk ξ) (hw : w.val ≠ 0) (ho : o.val = 0) :
    flatNorthArcLength k ξ w (2 * π / (k : ℝ)) /
      northFlatDist k ξ (Quotient.mk _ w) (Quotient.mk _ o) = 2 * π / (k : ℝ) := by
  rw [northFlatDist_vertex_radius k ξ w o ho, flatNorthArc_circumference k ξ w hw,
    mul_comm ‖w.val‖, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw)]

#print axioms flatNorthArc_dist_le
#print axioms flatNorthArcLength_eq
#print axioms flatNorthArc_circumference
#print axioms flatNorthArc_circumference_div_vertex_dist
#print axioms flatNorthArc_dist_shift
#print axioms flatNorthArc_short_chord
#print axioms flatNorthArc_period_iff
#print axioms flatNorthArc_fundamental_period
end CannasHarness.Smooth.Ch24WeightedCircle

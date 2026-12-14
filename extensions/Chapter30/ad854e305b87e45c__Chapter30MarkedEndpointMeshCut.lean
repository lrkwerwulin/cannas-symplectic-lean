import CannasHarness.Chapter30MarkedFiniteEndpointMesh
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact finite-mesh cuts and reversal of the actual oriented interval.
A rational cut is placed exactly at a grid vertex on cofinal meshes;
the reversal correction is precisely the two endpoints, not an
identification of left and right sums at a finite mesh. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I" => (Icc (0 : ℝ) 1)

theorem marked_endpoint_sum_cut (f : ℝ → E) (a c : ℝ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    let b := markedClockBetween a c (meshPoint (m+n) m)
    markedEndpointSum f (m+n) a c =
      markedEndpointSum f m a b + markedEndpointSum f n b c := by
  let b := markedClockBetween a c (meshPoint (m+n) m)
  change markedEndpointSum f (m+n) a c =
    markedEndpointSum f m a b + markedEndpointSum f n b c
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsum : 0 < (m : ℝ) + (n : ℝ) := add_pos hm' hn'
  have hL (i : ℕ) : markedClockBetween a b (meshPoint m i) =
      markedClockBetween a c (meshPoint (m+n) i) := by
    simp only [b,markedClockBetween,meshPoint,Nat.cast_add]
    field_simp
    ring
  have hR (i : ℕ) : markedClockBetween b c (meshPoint n i) =
      markedClockBetween a c (meshPoint (m+n) (m+i)) := by
    simp only [b,markedClockBetween,meshPoint,Nat.cast_add]
    field_simp
    ring
  have hwL : (b-a) * meshWidth m = (c-a) * meshWidth (m+n) := by
    simp only [b,markedClockBetween,meshPoint,meshWidth,Nat.cast_add]
    field_simp
    ring
  have hwR : (c-b) * meshWidth n = (c-a) * meshWidth (m+n) := by
    simp only [b,markedClockBetween,meshPoint,meshWidth,Nat.cast_add]
    field_simp
    ring
  simp only [markedEndpointSum,meshAverage,Function.comp_def,smul_smul,hwL,hwR,hL,hR,
    Finset.sum_range_add,smul_add]

private theorem endpoint_mesh_stride_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ => m*(k+1)) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_left (k+1) hm)

private theorem endpoint_grid_cut_stride {m n : ℕ}
    {k : ℕ} (hk : 0 < k) :
    meshPoint (m*k+n*k) (m*k) = meshPoint (m+n) m := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [meshPoint,Nat.cast_add,Nat.cast_mul]
  rw [← add_mul]
  exact mul_div_mul_right _ _ hk'

variable [CompleteSpace E]

theorem marked_endpoint_cut_nat {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a c : ℝ} (ha : a ∈ s) (hc : c ∈ s)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let b := markedClockBetween a c (meshPoint (m+n) m)
    markedEndpointIntegral f a c = markedEndpointIntegral f a b + markedEndpointIntegral f b c := by
  let b := markedClockBetween a c (meshPoint (m+n) m)
  change markedEndpointIntegral f a c = markedEndpointIntegral f a b + markedEndpointIntegral f b c
  have hmn : m < m+n := by omega
  have hb := markedClockBetween_mapsTo hs ha hc
    (actual_mesh_cell_left_mem (Nat.add_pos_left hm n) hmn)
  have hL := (marked_endpoint_sum_tendsto hK hs hf ha hb).comp (endpoint_mesh_stride_tendsto hm)
  have hR := (marked_endpoint_sum_tendsto hK hs hf hb hc).comp (endpoint_mesh_stride_tendsto hn)
  have hwhole := (marked_endpoint_sum_tendsto hK hs hf ha hc).comp
    (endpoint_mesh_stride_tendsto (Nat.add_pos_left hm n))
  have hEq (k : ℕ) : markedEndpointSum f ((m+n)*(k+1)) a c =
      markedEndpointSum f (m*(k+1)) a b + markedEndpointSum f (n*(k+1)) b c := by
    have h := marked_endpoint_sum_cut f a c (Nat.mul_pos hm (Nat.succ_pos k))
      (Nat.mul_pos hn (Nat.succ_pos k))
    dsimp only at h
    rw [endpoint_grid_cut_stride (Nat.succ_pos k),← Nat.add_mul] at h
    exact h
  exact tendsto_nhds_unique hwhole ((hL.add hR).congr' (Eventually.of_forall fun k => (hEq k).symm))

omit [CompleteSpace E] in
theorem marked_endpoint_sum_reverse_error (f : ℝ → E) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    markedEndpointSum f n b a =
      -markedEndpointSum f n a b + ((b-a)*meshWidth n) • (f a-f b) := by
  let g : ℕ → E := fun i => f (markedClockBetween a b (meshPoint n i))
  let h : ℕ → E := fun i => f (markedClockBetween b a (meshPoint n i))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfold :
      (∑ i ∈ Finset.range n, h i) = ∑ i ∈ Finset.range n, g (i+1) := by
    rw [← Finset.sum_range_reflect h n]
    refine Finset.sum_congr rfl fun i hi => congrArg f ?_
    have hi' := Finset.mem_range.1 hi
    have hNat : (n-1-i)+(i+1) = n := by omega
    have hRe : ((n-1-i : ℕ) : ℝ) + ((i+1 : ℕ) : ℝ) = n := by exact_mod_cast hNat
    change markedClockBetween b a (meshPoint n (n-1-i)) =
      markedClockBetween a b (meshPoint n (i+1))
    have hz : ((n-1-i : ℕ) : ℝ) = n - ((i+1 : ℕ) : ℝ) := by linarith only [hRe]
    unfold markedClockBetween meshPoint
    rw [hz]
    field_simp
    ring
  have h0 : g 0 = f a := by simp only [g,actual_mesh_point_zero,markedClockBetween_zero]
  have h1 : g n = f b := by simp only [g,actual_mesh_point_last hn,markedClockBetween_one]
  have hS : (∑ i ∈ Finset.range n, g (i+1)) =
      (∑ i ∈ Finset.range n, g i) + f b - f a := by
    apply (eq_sub_iff_add_eq).2
    calc
      _ = ∑ i ∈ Finset.range (n+1), g i := by rw [Finset.sum_range_succ' g n,h0]
      _ = _ := by rw [Finset.sum_range_succ g n,h1]
  unfold markedEndpointSum meshAverage
  simp only [smul_smul]
  change ((a-b)*meshWidth n) • (∑ i ∈ Finset.range n, h i) =
    -(((b-a)*meshWidth n) • ∑ i ∈ Finset.range n, g i) +
      ((b-a)*meshWidth n) • (f a-f b)
  have hh : (a-b)*meshWidth n = -((b-a)*meshWidth n) := by ring
  rw [hfold,hS,hh,neg_smul,smul_sub,smul_sub,smul_add]
  abel

theorem marked_endpoint_integral_reverse {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    markedEndpointIntegral f b a = -markedEndpointIntegral f a b := by
  have hw : Tendsto meshWidth atTop (𝓝 (0:ℝ)) :=
    (tendsto_add_atTop_iff_nat (f := meshWidth) 1).1 actual_mesh_width_tends_zero
  have hw' : Tendsto (fun n : ℕ => (b-a)*meshWidth n) atTop (𝓝 ((b-a)*0)) :=
    tendsto_const_nhds.mul hw
  have hc : Tendsto (fun n : ℕ => ((b-a)*meshWidth n) • (f a-f b)) atTop (𝓝 (0:E)) := by
    simpa only [mul_zero,zero_smul] using hw'.smul_const (f a-f b)
  have h := (marked_endpoint_sum_tendsto hK hs hf ha hb).neg.add hc
  rw [add_zero] at h
  exact tendsto_nhds_unique (marked_endpoint_sum_tendsto hK hs hf hb ha)
    (h.congr' (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (marked_endpoint_sum_reverse_error f a b hn).symm))

end Cannas.ActualCoisotropicAffine

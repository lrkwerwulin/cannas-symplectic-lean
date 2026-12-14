import CannasHarness.Chapter30MarkedActualAffineClock
import CannasHarness.Chapter11ActualContinuousMeshRefinement

/-! Actual oriented endpoint Riemann sums on the same affine clock.
The integrand is only continuous on the specified compact convex domain.
In particular, no supplied primitive or differentiation in time is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 350000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "I" => (Icc (0 : ℝ) 1)

def markedEndpointIntegrand (f : ℝ → E) (q : (ℝ × ℝ) × ℝ) : E :=
  f (markedClockBetween q.1.1 q.1.2 q.2)

def markedEndpointMean (f : ℝ → E) (a b : ℝ) : E :=
  jointMeshLimit (markedEndpointIntegrand f) (a,b)

def markedEndpointSum (f : ℝ → E) (n : ℕ) (a b : ℝ) : E :=
  (b-a) • meshAverage (f ∘ markedClockBetween a b) n

def markedEndpointIntegral (f : ℝ → E) (a b : ℝ) : E :=
  (b-a) • markedEndpointMean f a b

omit [NormedSpace ℝ E] in
theorem marked_endpoint_integrand_continuousOn {s : Set ℝ} (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    ContinuousOn (markedEndpointIntegrand f) ((s ×ˢ s) ×ˢ I) := by
  let m : (ℝ × ℝ) × ℝ → ℝ := fun q => markedClockBetween q.1.1 q.1.2 q.2
  have hm : Continuous m := by
    unfold m markedClockBetween
    fun_prop
  exact hf.comp hm.continuousOn fun q hq =>
    markedClockBetween_mapsTo hs hq.1.1 hq.1.2 hq.2

variable [CompleteSpace E]

theorem marked_endpoint_mean_uniform {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    TendstoUniformlyOn
      (fun n : ℕ => fun q : ℝ × ℝ => meshAverage (f ∘ markedClockBetween q.1 q.2) (n+1))
      (fun q : ℝ × ℝ => markedEndpointMean f q.1 q.2) atTop (s ×ˢ s) := by
  have H := actual_joint_mesh_limit_uniform_on_compact (hK.prod hK)
    (marked_endpoint_integrand_continuousOn hs hf)
  exact H

theorem marked_endpoint_mean_continuousOn {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    ContinuousOn (fun q : ℝ × ℝ => markedEndpointMean f q.1 q.2) (s ×ˢ s) := by
  refine (marked_endpoint_mean_uniform hK hs hf).continuousOn (Eventually.of_forall ?_).frequently
  intro n
  unfold meshAverage
  refine (continuousOn_finsetSum _ (fun i hi => ?_)).const_smul _
  have hm : Continuous (fun p : ℝ × ℝ => markedClockBetween p.1 p.2 (meshPoint (n+1) i)) := by
    unfold markedClockBetween
    fun_prop
  exact hf.comp hm.continuousOn fun p hp =>
    markedClockBetween_mapsTo hs hp.1 hp.2
      (actual_mesh_cell_left_mem (Nat.succ_pos n) (Finset.mem_range.1 hi))

theorem marked_endpoint_integral_continuousOn {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) :
    ContinuousOn (fun q : ℝ × ℝ => markedEndpointIntegral f q.1 q.2) (s ×ˢ s) :=
  (continuous_snd.sub continuous_fst).continuousOn.smul
    (marked_endpoint_mean_continuousOn hK hs hf)

theorem marked_endpoint_mean_tendsto {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    Tendsto (fun n : ℕ => meshAverage (f ∘ markedClockBetween a b) n) atTop
      (𝓝 (markedEndpointMean f a b)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu : TendstoUniformlyOn
      (fun n : ℕ => fun q : ℝ × ℝ => meshAverage (f ∘ markedClockBetween q.1 q.2) (n+1))
      (fun q : ℝ × ℝ => markedEndpointMean f q.1 q.2) atTop (s ×ˢ s) :=
    marked_endpoint_mean_uniform hK hs hf
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hu ε hε)
  refine ⟨N+1,fun n hn => ?_⟩
  have he : n-1+1 = n := by omega
  have h := hN (n-1) (by omega) (a,b) (show (a,b) ∈ s ×ˢ s from ⟨ha,hb⟩)
  change dist (markedEndpointMean f a b)
    (meshAverage (f ∘ markedClockBetween a b) (n-1+1)) < ε at h
  rwa [he,dist_comm] at h

theorem marked_endpoint_sum_tendsto {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f : ℝ → E} (hf : ContinuousOn f s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    Tendsto (fun n : ℕ => markedEndpointSum f n a b) atTop (𝓝 (markedEndpointIntegral f a b)) := by
  change Tendsto (fun n : ℕ => (b-a) • meshAverage (f ∘ markedClockBetween a b) n) atTop
    (𝓝 ((b-a) • markedEndpointMean f a b))
  exact (marked_endpoint_mean_tendsto hK hs hf ha hb).const_smul (b-a)

/-- The full signed, un-normalized sums converge uniformly as BOTH endpoints
vary in the same closed compact interval. -/
theorem marked_endpoint_sum_uniform_Icc {l r : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc l r)) :
    TendstoUniformlyOn (fun n : ℕ => fun q : ℝ × ℝ => markedEndpointSum f (n+1) q.1 q.2)
      (fun q : ℝ × ℝ => markedEndpointIntegral f q.1 q.2) atTop (Icc l r ×ˢ Icc l r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let M : ℝ := max 1 (r-l)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1
    (marked_endpoint_mean_uniform isCompact_Icc (convex_Icc l r) hf)) (ε/M)
      (div_pos hε hM)] with n hn q hq
  have hlen : |q.2-q.1| ≤ M := by
    rcases (show l ≤ q.1 ∧ q.1 ≤ r from hq.1) with ⟨ha,hA⟩
    rcases (show l ≤ q.2 ∧ q.2 ≤ r from hq.2) with ⟨hb,hB⟩
    exact (abs_le.2 ⟨by linarith only [hb,hA],by linarith only [ha,hB]⟩).trans (le_max_right _ _)
  rw [dist_eq_norm,markedEndpointIntegral,markedEndpointSum,← smul_sub,norm_smul,Real.norm_eq_abs]
  have hsmall := hn q hq
  rw [dist_eq_norm] at hsmall
  calc
    _ ≤ M * ‖markedEndpointMean f q.1 q.2 - meshAverage (f ∘ markedClockBetween q.1 q.2) (n+1)‖ :=
      mul_le_mul_of_nonneg_right hlen (norm_nonneg _)
    _ < M * (ε/M) := mul_lt_mul_of_pos_left hsmall hM
    _ = ε := by field_simp

omit [CompleteSpace E] in
theorem marked_endpoint_integral_self (f : ℝ → E) (a : ℝ) :
    markedEndpointIntegral f a a = 0 := by simp [markedEndpointIntegral]

omit [CompleteSpace E] in
theorem marked_mesh_average_const (z : E) {n : ℕ} (hn : 0 < n) :
    meshAverage (fun _ : ℝ => z) n = z := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [meshAverage, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, meshWidth, div_mul_cancel₀ _ hne, one_smul]

omit [CompleteSpace E] in
theorem marked_mesh_average_sub (f g : ℝ → E) (n : ℕ) :
    meshAverage (fun t => f t - g t) n = meshAverage f n - meshAverage g n := by
  simp only [meshAverage,Finset.sum_sub_distrib,smul_sub]

omit [CompleteSpace E] in
theorem marked_mesh_average_norm_le {f : ℝ → E} {n : ℕ} (hn : 0 < n) {C : ℝ}
    (hC : ∀ t ∈ I, ‖f t‖ ≤ C) :
    ‖meshAverage f n‖ ≤ C := by
  have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [meshAverage,norm_smul,Real.norm_eq_abs,abs_of_pos (actual_mesh_width_pos hn)]
  calc
    _ ≤ meshWidth n * (∑ _i ∈ Finset.range n, C) :=
      mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
          hC _ (actual_mesh_cell_left_mem hn (Finset.mem_range.1 hi))))
        (actual_mesh_width_pos hn).le
    _ = C := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,meshWidth]
      field_simp

theorem marked_endpoint_mean_diagonal (f : ℝ → E) (a : ℝ) :
    markedEndpointMean f a a = f a := by
  have hlim := marked_endpoint_mean_tendsto (isCompact_singleton (x := a))
    (convex_singleton a) (continuousOn_singleton f a) (Set.mem_singleton a) (Set.mem_singleton a)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simpa only [Function.comp_def,markedClockBetween,sub_self,zero_mul,add_zero] using
    (marked_mesh_average_const (f a) hn).symm

theorem marked_endpoint_mean_sub_norm_le {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f g : ℝ → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    {a b C : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hC : ∀ u ∈ I,
      ‖f (markedClockBetween a b u) - g (markedClockBetween a b u)‖ ≤ C) :
    ‖markedEndpointMean f a b - markedEndpointMean g a b‖ ≤ C := by
  have H := ((marked_endpoint_mean_tendsto hK hs hf ha hb).sub
    (marked_endpoint_mean_tendsto hK hs hg ha hb)).norm
  apply le_of_tendsto H
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [← marked_mesh_average_sub]
  exact marked_mesh_average_norm_le hn hC

/-- True sup bound on the normalized signed endpoint integral difference. -/
theorem marked_endpoint_integral_sub_norm_le {s : Set ℝ} (hK : IsCompact s) (hs : Convex ℝ s)
    {f g : ℝ → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    {a b C : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hC : ∀ u ∈ I,
      ‖f (markedClockBetween a b u) - g (markedClockBetween a b u)‖ ≤ C) :
    ‖markedEndpointIntegral f a b - markedEndpointIntegral g a b‖ ≤ |b-a| * C := by
  rw [markedEndpointIntegral,markedEndpointIntegral,← smul_sub,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (marked_endpoint_mean_sub_norm_le hK hs hf hg ha hb hC)
    (abs_nonneg _)

end Cannas.ActualCoisotropicAffine

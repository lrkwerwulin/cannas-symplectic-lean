import CannasHarness.Chapter30MarkedFiniteEndpointMesh

/-! Mixed order of the actual signed endpoint meshes on a positive-width
rectangle with arbitrary endpoints. The annular application uses a
nonzero lower radial endpoint. The swap is equality of the same-size
finite sums, not Fubini for a supplied measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
noncomputable section
open Set Filter Topology Function Metric
open scoped BigOperators

namespace CannasHarness.Smooth.HW23ActualAnnulusMeshSwap
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.Ch11ActualRadialMesh

private theorem endpoint_inner_uniform {a b c d : ℝ} (hcd : c < d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    TendstoUniformlyOn
      (fun n : ℕ => fun s : ℝ => markedEndpointSum (fun t => f (s,t)) (n+1) c d)
      (fun s : ℝ => markedEndpointIntegral (fun t => f (s,t)) c d) atTop (Icc a b) := by
  let F : ℝ × ℝ → ℝ := fun z => f (z.1,markedClockBetween c d z.2)
  have hF : ContinuousOn F (Icc a b ×ˢ Icc (0:ℝ) 1) := by
    let g : ℝ × ℝ → ℝ × ℝ := fun z => (z.1,markedClockBetween c d z.2)
    have hg : Continuous g := by unfold g markedClockBetween; fun_prop
    refine hf.comp hg.continuousOn (fun z hz => ?_)
    exact ⟨hz.1,markedClockBetween_mapsTo (convex_Icc c d) ⟨le_rfl,hcd.le⟩
      ⟨hcd.le,le_rfl⟩ hz.2⟩
  have h := actual_joint_mesh_limit_uniform_on_compact isCompact_Icc hF
  have hw := sub_pos.mpr hcd
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε/(d-c)) (div_pos hε hw)] with n hn s hs
  have hu := hn s hs
  change dist (jointMeshLimit F s) (meshAverage (fun t => F (s,t)) (n+1)) < ε/(d-c) at hu
  rw [Real.dist_eq] at hu
  simp only [markedEndpointIntegral,markedEndpointSum,smul_eq_mul]
  change dist ((d-c) * jointMeshLimit F s)
    ((d-c) * meshAverage (fun t => F (s,t)) (n+1)) < ε
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos hw]
  calc
    _ < (d-c)*(ε/(d-c)) := mul_lt_mul_of_pos_left hu hw
    _ = ε := by field_simp

theorem markedRectangleInnerEndpoint_continuousOn {a b c d : ℝ} (hcd : c < d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun s : ℝ => markedEndpointIntegral (fun t => f (s,t)) c d) (Icc a b) := by
  refine (endpoint_inner_uniform hcd f hf).continuousOn (Eventually.of_forall ?_).frequently
  intro n
  unfold markedEndpointSum meshAverage
  apply ContinuousOn.const_smul
  apply ContinuousOn.const_smul
  refine continuousOn_finsetSum _ (fun i hi => ?_)
  have hg : Continuous (fun s : ℝ => (s,markedClockBetween c d (meshPoint (n+1) i))) :=
    continuous_id.prodMk continuous_const
  refine hf.comp hg.continuousOn (fun s hs => ?_)
  exact ⟨hs,markedClockBetween_mapsTo (convex_Icc c d) ⟨le_rfl,hcd.le⟩
    ⟨hcd.le,le_rfl⟩ (actual_mesh_cell_left_mem (Nat.succ_pos n) (Finset.mem_range.1 hi))⟩

private theorem outer_endpoint_sum_diff_bound
    {a b C : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hC : ∀ x ∈ Icc a b, |f x-g x| ≤ C) :
    |markedEndpointSum f n a b - markedEndpointSum g n a b| ≤ (b-a)*C := by
  rw [markedEndpointSum,markedEndpointSum,← smul_sub,← marked_mesh_average_sub,
    ← Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  apply marked_mesh_average_norm_le hn
  intro u hu
  have h := hC _ (markedClockBetween_mapsTo (convex_Icc a b) ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hu)
  simpa only [Function.comp_def,Real.norm_eq_abs] using h

private theorem rectangle_endpoints_diagonal {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    Tendsto (fun n : ℕ =>
      markedEndpointSum (fun s => markedEndpointSum (fun t => f (s,t)) (n+1) c d) (n+1) a b)
      atTop (𝓝 (markedEndpointIntegral (fun s => markedEndpointIntegral (fun t => f (s,t)) c d) a b)) := by
  let A : ℝ → ℝ := fun s => markedEndpointIntegral (fun t => f (s,t)) c d
  let Q : ℕ → ℝ → ℝ := fun n s => markedEndpointSum (fun t => f (s,t)) (n+1) c d
  have hA : ContinuousOn A (Icc a b) := markedRectangleInnerEndpoint_continuousOn hcd f hf
  have hOut := marked_endpoint_sum_tendsto isCompact_Icc (convex_Icc a b) hA
    (a := a) (b := b) ⟨le_rfl,hab.le⟩ ⟨hab.le,le_rfl⟩
  have hOut' : Tendsto (fun n : ℕ => markedEndpointSum A (n+1) a b)
      atTop (𝓝 (markedEndpointIntegral A a b)) :=
    hOut.comp (tendsto_add_atTop_nat 1)
  have hU := endpoint_inner_uniform hcd f hf
  have hw := sub_pos.mpr hab
  have hDiff : Tendsto (fun n : ℕ =>
      markedEndpointSum (Q n) (n+1) a b - markedEndpointSum A (n+1) a b) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε / (2*(b-a)))
      (div_pos hε (mul_pos (by norm_num) hw))] with n hn
    rw [Real.dist_eq,sub_zero]
    have hError := outer_endpoint_sum_diff_bound hab.le (Q n) A (n+1) (Nat.succ_pos n)
      (C := ε/(2*(b-a))) (fun s hs => by
        have h := hn s hs
        rw [Real.dist_eq,abs_sub_comm] at h
        exact h.le)
    have hHalf : (b-a) * (ε / (2*(b-a))) = ε/2 := by field_simp
    exact hError.trans_lt (by rw [hHalf]; linarith only [hε])
  have hLim := hDiff.add hOut'
  simpa only [sub_add_cancel,zero_add] using hLim

/-- Swapping the variable order at equal mesh sizes is an actual
finite sum equality for the same affine endpoint clocks. No
regularity, positivity or measure is needed for this finite step. -/
theorem markedRectangleEndpointSum_swap (f : ℝ × ℝ → ℝ) (n : ℕ) (a b c d : ℝ) :
    markedEndpointSum (fun s => markedEndpointSum (fun t => f (s,t)) n c d) n a b =
      markedEndpointSum (fun t => markedEndpointSum (fun s => f (s,t)) n a b) n c d := by
  simp only [markedEndpointSum,meshAverage,smul_eq_mul,Function.comp_def]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

/-- Mixed order of the actual signed endpoint integrals on a genuine
compact rectangle with arbitrary positive-width endpoint clocks.
Both orders are the limits of the same verified finite mesh sequence. -/
theorem markedRectangleEndpointIntegral_swap {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (Icc a b ×ˢ Icc c d)) :
    markedEndpointIntegral (fun s => markedEndpointIntegral (fun t => f (s,t)) c d) a b =
      markedEndpointIntegral (fun t => markedEndpointIntegral (fun s => f (s,t)) a b) c d := by
  have hSwap : ContinuousOn (fun q : ℝ × ℝ => f (q.2,q.1)) (Icc c d ×ˢ Icc a b) := by
    exact hf.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hq => ⟨hq.2,hq.1⟩)
  have hF := rectangle_endpoints_diagonal hab hcd f hf
  have hG := rectangle_endpoints_diagonal hcd hab (fun q : ℝ × ℝ => f (q.2,q.1)) hSwap
  exact tendsto_nhds_unique hF (hG.congr (fun n => (markedRectangleEndpointSum_swap f (n+1) a b c d).symm))

#print axioms markedRectangleEndpointSum_swap
#print axioms markedRectangleEndpointIntegral_swap
end CannasHarness.Smooth.HW23ActualAnnulusMeshSwap

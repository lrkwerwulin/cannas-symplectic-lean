import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Group.Bounded

/-! A genuine compact-operator Palais–Smale mechanism. The asymptotic
linear term need not be positive: nonzero and non-eigenvalue suffice.
Every sequence with residual tending to zero has a strongly convergent
subsequence whose limit solves the full nonlinear equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology Module End
open scoped NNReal

namespace CannasHarness.Smooth.Ch11ViterboCompactPalaisSmale
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem viterbo_compact_asymptotic_residual_bounded
    (K : X→L[ℝ]X) (hK : IsCompactOperator K) {a : ℝ} (ha : a≠0)
    (hSpec : ¬HasEigenvalue K.toLinearMap a) (N : X→X) {B : ℝ}
    (hB : ∀u,‖N u-a•u‖≤B) (u : ℕ→X)
    (hRes : Tendsto (fun n=>N (u n)-K (u n)) atTop (𝓝 0)) :
    ∃ R : ℝ,∀ n,‖u n‖≤R := by
  obtain ⟨C,hC⟩ := hK.antilipschitz_of_not_hasEigenvalue ha hSpec
  let A : X→L[ℝ]X := K-a•1
  have hC' : AntilipschitzWith C A := hC
  have hA (u : X) : ‖u‖≤(C:ℝ)*‖K u-a•u‖ := by
    have h := hC'.le_mul_dist u 0
    rw [map_zero,dist_zero_right,dist_zero_right] at h
    exact h
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ hRes).exists_norm_le
  refine ⟨(C:ℝ)*(R+B),fun n=>?_⟩
  have he : K (u n)-a•u n=(K (u n)-N (u n))+(N (u n)-a•u n) := by abel
  apply (hA (u n)).trans
  apply mul_le_mul_of_nonneg_left _ C.2
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hB _))
  rw [norm_sub_rev]
  exact hR _ ⟨n,rfl⟩

theorem viterbo_compact_asymptotic_residual_subsequence
    (K : X→L[ℝ]X) (hK : IsCompactOperator K) {a : ℝ} (ha : a≠0)
    (hSpec : ¬HasEigenvalue K.toLinearMap a) (N Q : X→X)
    (hQN : LeftInverse Q N) (hNQ : RightInverse Q N) (hQ : Continuous Q)
    {B : ℝ} (hB : ∀u,‖N u-a•u‖≤B) (u : ℕ→X)
    (hRes : Tendsto (fun n=>N (u n)-K (u n)) atTop (𝓝 0)) :
    ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧ N x=K x := by
  obtain ⟨R,hR⟩ := viterbo_compact_asymptotic_residual_bounded K hK ha hSpec N hB u hRes
  obtain ⟨C,hC,hCK⟩ := hK.image_closedBall_subset_compact R
  have hL (n : ℕ) : K (u n)∈C := hCK ⟨u n,by simpa only [Metric.mem_closedBall,dist_zero_right] using hR n,rfl⟩
  obtain ⟨z,_,σ,hσ,hKσ⟩ := hC.tendsto_subseq hL
  have hRσ := hRes.comp hσ.tendsto_atTop
  have hNσ : Tendsto (fun n=>N (u (σ n))) atTop (𝓝 z) := by
    have hh := hRσ.add hKσ
    change Tendsto (fun n=>(N (u (σ n))-K (u (σ n)))+K (u (σ n))) atTop (𝓝 (0+z)) at hh
    simpa only [sub_add_cancel,zero_add] using hh
  let x := Q z
  have hu : Tendsto (u∘σ) atTop (𝓝 x) := by
    have h := (hQ.continuousAt : ContinuousAt Q z).tendsto.comp hNσ
    change Tendsto (fun n=>Q (N (u (σ n)))) atTop (𝓝 x) at h
    have heq : (fun n=>Q (N (u (σ n))))=u∘σ := funext fun n=>hQN (u (σ n))
    rwa [heq] at h
  have he : K x=z := tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp hu) hKσ
  exact ⟨x,σ,hσ,hu,(hNQ z).trans he.symm⟩

#print axioms viterbo_compact_asymptotic_residual_bounded
#print axioms viterbo_compact_asymptotic_residual_subsequence
end CannasHarness.Smooth.Ch11ViterboCompactPalaisSmale

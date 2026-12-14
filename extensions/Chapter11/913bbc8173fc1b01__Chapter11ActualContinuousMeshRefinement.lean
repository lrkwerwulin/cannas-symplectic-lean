import CannasHarness.Chapter11ActualFiniteMeshParameterFTC
import Mathlib.Topology.MetricSpace.Cauchy

/-! The actual left Riemann means used in the radial construction
converge uniformly on compact parameter blocks. The proof reindexes
the common product refinement and estimates each sample difference;
no integration or fundamental-theorem-of-calculus API is imported. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped Topology BigOperators

theorem actual_mesh_range_mul_blocks {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (N M : ℕ) :
    (∑ k ∈ Finset.range (N*M), f k) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, f (i*M+j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem actual_mesh_refined_point_mem {N M i j : ℕ}
    (hN : 0 < N) (hM : 0 < M) (hj : j < M) :
    meshPoint (N*M) (i*M+j) ∈ Icc (meshPoint N i) (meshPoint N (i+1)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hj' : (j : ℝ) < M := by exact_mod_cast hj
  have hj0 : 0 ≤ (j : ℝ) := by positivity
  constructor
  · simp only [meshPoint, Nat.cast_mul, Nat.cast_add]
    apply (div_le_div_iff₀ hn (mul_pos hn hm)).2
    nlinarith only [mul_nonneg hj0 hn.le]
  · simp only [meshPoint, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    apply (div_le_div_iff₀ (mul_pos hn hm) hn).2
    nlinarith only [mul_le_mul_of_nonneg_right hj'.le hn.le]

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_mesh_refinement_sub_eq {N M : ℕ} (hM : 0 < M) (f : ℝ → E) :
    meshAverage f (N*M) - meshAverage f N =
      meshWidth (N*M) • ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M,
        (f (meshPoint (N*M) (i*M+j)) - f (meshPoint N i)) := by
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hw : meshWidth (N*M) * (M : ℝ) = meshWidth N := by
    rw [meshWidth, meshWidth, Nat.cast_mul, ← div_div]
    exact div_mul_cancel₀ _ hm
  simp only [Finset.sum_sub_distrib, smul_sub]
  have hrep : meshWidth (N*M) •
      (∑ i ∈ Finset.range N, ∑ _j ∈ Finset.range M, f (meshPoint N i)) =
        meshAverage f N := by
    simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [← Finset.smul_sum, smul_smul, hw]
    rfl
  rw [hrep, meshAverage, actual_mesh_range_mul_blocks]

theorem actual_mesh_refinement_error {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {f : ℝ → E} {ε : ℝ}
    (herr : ∀ i < N, ∀ t ∈ Icc (meshPoint N i) (meshPoint N (i+1)),
       ‖f t - f (meshPoint N i)‖ ≤ ε) :
    ‖meshAverage f (N*M) - meshAverage f N‖ ≤ ε := by
  have hnm := Nat.mul_pos hN hM
  let r : ℕ → ℕ → E := fun i j =>
    f (meshPoint (N*M) (i*M+j)) - f (meshPoint N i)
  rw [actual_mesh_refinement_sub_eq hM, norm_smul, Real.norm_eq_abs,
     abs_of_pos (actual_mesh_width_pos hnm)]
  change meshWidth (N*M) * ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, r i j‖ ≤ ε
  have hsum : ‖∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, r i j‖ ≤
      ∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range M, ε :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i hi =>
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun _j hj =>
        herr i (Finset.mem_range.1 hi) _ (actual_mesh_refined_point_mem hN hM
          (Finset.mem_range.1 hj))
  calc
    _ ≤ meshWidth (N*M) * (∑ _i ∈ Finset.range N, ∑ _j ∈ Finset.range M, ε) :=
      mul_le_mul_of_nonneg_left hsum (actual_mesh_width_pos hnm).le
    _ = ε := by
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, meshWidth, Nat.cast_mul]
      field_simp

theorem actual_equal_mesh_uniform_cauchy_on_compact {K : Set P} (hK : IsCompact K)
    {F : P × ℝ → E} (hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1)) :
    UniformCauchySeqOn (fun n : ℕ => fun x : P => meshAverage (fun t => F (x,t)) (n+1))
      atTop K := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hUC := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.1 hUC (ε/3) (by positivity)
  have ht : ∀ᶠ n : ℕ in atTop, meshWidth (n+1) < δ :=
    (tendsto_order.1 actual_mesh_width_tends_zero).2 δ hδ
  obtain ⟨B,hB⟩ := eventually_atTop.1 ht
  refine ⟨B,?_⟩
  intro m hm n hn x hx
  let g : ℝ → E := fun t => F (x,t)
  have herr (k : ℕ) (hk : B ≤ k) (J : ℕ) (hJ : 0 < J) :
      dist (meshAverage g ((k+1)*J)) (meshAverage g (k+1)) ≤ ε/3 := by
    rw [dist_eq_norm]
    apply actual_mesh_refinement_error (Nat.succ_pos k) hJ
    intro i hi t ht'
    have hdist : dist (x,t) (x,meshPoint (k+1) i) < δ := by
      rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht'.1)]
      have hh := sub_le_sub_right ht'.2 (meshPoint (k+1) i)
      rw [actual_mesh_cell_width] at hh
      exact hh.trans_lt (hB k hk)
    rw [← dist_eq_norm]
    exact (hclose (x,t) ⟨hx,actual_mesh_cell_closed_subinterval (Nat.succ_pos k) hi ht'⟩
      (x,meshPoint (k+1) i) ⟨hx,actual_mesh_cell_left_mem (Nat.succ_pos k) hi⟩ hdist).le
  have hm' := herr m hm (n+1) (Nat.succ_pos n)
  have hn' := herr n hn (m+1) (Nat.succ_pos m)
  rw [Nat.mul_comm (n+1) (m+1)] at hn'
  change dist (meshAverage g (m+1)) (meshAverage g (n+1)) < ε
  calc
    _ ≤ dist (meshAverage g (m+1)) (meshAverage g ((m+1)*(n+1))) +
        dist (meshAverage g ((m+1)*(n+1))) (meshAverage g (n+1)) := dist_triangle _ _ _
    _ ≤ ε/3 + ε/3 := add_le_add (by rwa [dist_comm]) hn'
    _ < ε := by linarith only [hε]

def jointMeshLimit (F : P × ℝ → E) (x : P) : E :=
  limUnder atTop (fun n : ℕ => meshAverage (fun t => F (x,t)) (n+1))

theorem actual_joint_mesh_limit_uniform_on_compact [CompleteSpace E]
    {K : Set P} (hK : IsCompact K) {F : P × ℝ → E}
    (hF : ContinuousOn F (K ×ˢ Icc (0 : ℝ) 1)) :
    TendstoUniformlyOn (fun n : ℕ => fun x : P => meshAverage (fun t => F (x,t)) (n+1))
      (jointMeshLimit F) atTop K := by
  have hC := actual_equal_mesh_uniform_cauchy_on_compact hK hF
  refine hC.tendstoUniformlyOn_of_tendsto (fun x hx => ?_)
  have hCx : CauchySeq (fun n : ℕ => meshAverage (fun t => F (x,t)) (n+1)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨B,hB⟩ := Metric.uniformCauchySeqOn_iff.1 hC ε hε
    exact ⟨B,fun m hm n hn => hB m hm n hn x hx⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hCx)

#print axioms actual_mesh_range_mul_blocks
#print axioms actual_mesh_refined_point_mem
#print axioms actual_mesh_refinement_sub_eq
#print axioms actual_mesh_refinement_error
#print axioms actual_equal_mesh_uniform_cauchy_on_compact
#print axioms actual_joint_mesh_limit_uniform_on_compact
end CannasHarness.Smooth.Ch11ActualRadialMesh

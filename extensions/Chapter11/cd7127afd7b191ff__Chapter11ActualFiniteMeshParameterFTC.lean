import CannasHarness.Chapter11ActualFiniteMeshFTCError
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform convergence of actual equal-mesh derivative averages on
a compact parameter block. Uniform continuity is supplied by the
true joint derivative on precisely that block. No integral import. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualRadialMesh
open Set Filter
open scoped Topology

theorem actual_mesh_width_tends_zero :
    Tendsto (fun n : ℕ => meshWidth (n+1)) atTop (𝓝 0) := by
  change Tendsto ((fun n : ℕ => (1 : ℝ) / n) ∘ (fun a : ℕ => a+1)) atTop (𝓝 0)
  exact (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

variable {P E : Type*} [PseudoMetricSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_equal_mesh_uniform_on_compact_parameters
    {K : Set P} (hK : IsCompact K) {F D : P × ℝ → E}
    (hD : ContinuousOn D (K ×ˢ Icc (0 : ℝ) 1))
    (hf : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun z => F (x,z)) (D (x,t)) t) :
    TendstoUniformlyOn (fun n : ℕ => fun x : P => meshAverage (fun t => D (x,t)) (n+1))
      (fun x => F (x,1) - F (x,0)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hUC := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hD
  obtain ⟨δ,hδ,hcond⟩ := Metric.uniformContinuousOn_iff.1 hUC (ε/2) (half_pos hε)
  filter_upwards [(tendsto_order.1 actual_mesh_width_tends_zero).2 δ hδ] with n hn
  intro x hx
  have hN : 0 < n+1 := Nat.succ_pos n
  have hn' : meshWidth (n+1) < δ := hn
  have herr : ‖F (x,1) - F (x,0) - meshAverage (fun t => D (x,t)) (n+1)‖ ≤ ε/2 := by
    apply actual_equal_mesh_ftc_error hN (hf x hx)
    intro k hk t ht
    have ht' := actual_mesh_cell_closed_subinterval hN hk ht
    have hm := actual_mesh_cell_left_mem hN hk
    have hdist : dist (x,t) (x,meshPoint (n+1) k) < δ := by
      rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hh := sub_le_sub_right ht.2 (meshPoint (n+1) k)
      rw [actual_mesh_cell_width] at hh
      exact hh.trans_lt hn'
    exact (by
      rw [← dist_eq_norm]
      exact (hcond (x,t) ⟨hx,ht'⟩ (x,meshPoint (n+1) k) ⟨hx,hm⟩ hdist).le)
  rw [dist_eq_norm]
  exact herr.trans_lt (half_lt_self hε)

#print axioms actual_mesh_width_tends_zero
#print axioms actual_equal_mesh_uniform_on_compact_parameters
end CannasHarness.Smooth.Ch11ActualRadialMesh


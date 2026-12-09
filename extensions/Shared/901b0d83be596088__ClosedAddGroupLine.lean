import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.MulAction

set_option autoImplicit false
open Set Filter
open scoped Topology

namespace CannasHarness.ClosedAddGroupLine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An accumulating closed additive subgroup contains a nonzero real line.
Integer rounding is used only in the unnormalized subgroup. -/
theorem exists_real_line_of_nonzero_sequence (G : AddSubgroup E) (hG : IsClosed (G : Set E))
    (a : ℕ → E) (ha : ∀ n, a n ∈ G) (hn : ∀ n, a n ≠ 0)
    (hz : Tendsto a atTop (𝓝 0)) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ t : ℝ, t • v ∈ G := by
  let b : ℕ → E := fun n ↦ ‖a n‖⁻¹ • a n
  have hb (n : ℕ) : b n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖a n‖⁻¹ • a n‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn n))]
  obtain ⟨v,hv,u,hu,hbu⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hb
  refine ⟨v, ?_, fun t ↦ ?_⟩
  · simpa only [Metric.mem_sphere, dist_zero_right] using hv
  let ρ (n : ℕ) : ℝ := ‖a (u n)‖
  have hρ (n : ℕ) : 0 < ρ n := norm_pos_iff.mpr (hn _)
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    simpa only [ρ, Function.comp_apply, norm_zero] using (hz.comp hu.tendsto_atTop).norm
  let k (n : ℕ) : ℤ := ⌊t / ρ n⌋
  let c (n : ℕ) : ℝ := (k n : ℝ) * ρ n
  have hc (n : ℕ) : ‖c n - t‖ ≤ ρ n := by
    have hlo : c n ≤ t := (le_div_iff₀ (hρ n)).mp (Int.floor_le _)
    have hhi : t < c n + ρ n := by
      have h := (div_lt_iff₀ (hρ n)).mp (Int.lt_floor_add_one (t / ρ n))
      simpa only [add_mul, one_mul] using h
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  have hct : Tendsto c atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hc n) hρ0)
  have hh : Tendsto (fun n ↦ c n • (b ∘ u) n) atTop (𝓝 (t • v)) := hct.smul hbu
  refine hG.mem_of_tendsto hh (Eventually.of_forall fun n ↦ ?_)
  have he : c n • (b ∘ u) n = k n • a (u n) := by
    change (((k n : ℝ) * ρ n) • (ρ n)⁻¹ • a (u n)) = _
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (hρ n)), mul_one,
      Int.cast_smul_eq_zsmul]
  rw [he]
  exact G.zsmul_mem (ha (u n)) (k n)

/-- With no nontrivial real line, a closed finite-dimensional additive
subgroup is discrete in its subspace topology. -/
theorem discrete_of_no_real_line (G : AddSubgroup E) (hG : IsClosed (G : Set E))
    (hline : ∀ v : E, (∀ t : ℝ, t • v ∈ G) → v = 0) : DiscreteTopology G := by
  rw [discreteTopology_iff_isOpen_singleton_zero]
  by_contra h
  have hn : ({0} : Set G) ∉ 𝓝 (0 : G) := by
    intro hzero
    exact h (isOpen_iff_mem_nhds.mpr (fun x hx ↦ by
      have hx' : x = 0 := mem_singleton_iff.mp hx
      simpa only [hx'] using hzero))
  have hcl : (0 : G) ∈ closure (({0} : Set G)ᶜ) := by
    rw [closure_compl, mem_compl_iff]
    exact fun ho ↦ hn (mem_interior_iff_mem_nhds.mp ho)
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hcl
  have ht' : Tendsto (fun n ↦ (a n : E)) atTop (𝓝 0) :=
    continuous_subtype_val.continuousAt.tendsto.comp ht
  obtain ⟨v,hv,hvg⟩ := exists_real_line_of_nonzero_sequence G hG
    (fun n ↦ (a n : E)) (fun n ↦ (a n).property)
    (fun n h0 ↦ ha n (mem_singleton_iff.mpr (Subtype.ext h0))) ht'
  rw [hline v hvg, norm_zero] at hv
  exact zero_ne_one hv

end CannasHarness.ClosedAddGroupLine

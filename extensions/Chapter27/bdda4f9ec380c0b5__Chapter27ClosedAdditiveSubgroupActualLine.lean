import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

noncomputable section
open Set Function Filter Metric Topology
namespace CannasHarness.Smooth.Ch27ClosedLiftLattice
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The genuine space of vectors whose WHOLE real line lies in the
actual additive subgroup, not a supplied Lie algebra or submanifold. -/
def fullRealLineSpace (A : AddSubgroup V) : Submodule ℝ V where
  carrier := {v | ∀ t : ℝ, t • v ∈ A}
  zero_mem' := by intro t; simp
  add_mem' := by
    intro x y hx hy t
    rw [smul_add]
    exact A.add_mem (hx t) (hy t)
  smul_mem' := by
    intro t x hx r
    rw [smul_smul]
    exact hx (r*t)

@[simp] theorem mem_fullRealLineSpace (A : AddSubgroup V) (v : V) :
    v ∈ fullRealLineSpace A ↔ ∀ t : ℝ, t • v∈A := Iff.rfl

theorem full_real_line_space_subset (A : AddSubgroup V) :
    (fullRealLineSpace A : Set V) ⊆ A := by
  intro v hv
  simpa using hv (1 : ℝ)

omit [NormedSpace ℝ V] in
/-- If the actual subgroup lacks a neighborhood isolating zero, it has
nonzero elements at every positive scale in the original topology. -/
theorem actual_nondiscrete_subgroup_near_zero (A : AddSubgroup V)
    (hND : ¬ DiscreteTopology A) (ε : ℝ) (hε : 0<ε) :
    ∃ v : V, v∈A ∧ v≠0 ∧ ‖v‖<ε := by
  by_cases hEx : ∃ v : V, v∈A ∧ v≠0 ∧ ‖v‖<ε
  · exact hEx
  · exfalso
    apply hND
    rw [discreteTopology_iff_isOpen_singleton_zero,isOpen_induced_iff]
    refine ⟨ball (0 : V) ε,isOpen_ball,?_⟩
    ext x
    rw [mem_preimage,mem_ball,dist_zero_right,mem_singleton_iff]
    constructor
    · intro hx
      by_contra hz
      exact hEx ⟨x,x.property,fun h => hz (Subtype.ext h),hx⟩
    · intro hx
      subst x
      simpa using hε

variable [FiniteDimensional ℝ V]

/-- Elementary native substitute for the zero-dimensional direction
of the closed subgroup theorem. Normalize genuine nonzero small
elements, extract a limit on the compact unit sphere, and approximate
EVERY real multiple of that limit by integer multiples in the actual
closed subgroup. No given smooth subgroup or rationality input. -/
theorem closed_nondiscrete_subgroup_has_actual_real_line (A : AddSubgroup V)
    (hA : IsClosed (A : Set V)) (hND : ¬ DiscreteTopology A) :
    ∃ v : V, v≠0 ∧ v∈fullRealLineSpace A := by
  have hN (n : ℕ) : ∃ v : V, v∈A ∧ v≠0 ∧ ‖v‖<1/((n : ℝ)+1) :=
    actual_nondiscrete_subgroup_near_zero A hND _ (by positivity)
  choose x hxA hx0 hSmall using hN
  let r (n : ℕ) := ‖x n‖
  have hr (n : ℕ) : 0<r n := norm_pos_iff.mpr (hx0 n)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hSmall n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let u (n : ℕ) := (r n)⁻¹ • x n
  have hS (n : ℕ) : u n∈sphere (0 : V) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hr n))]
    change (r n)⁻¹*r n=1
    exact inv_mul_cancel₀ (hr n).ne'
  obtain ⟨v,hv,σ,hσ,hu⟩ := (isCompact_sphere (0 : V) 1).isSeqCompact hS
  have hv0 : v≠0 := by intro h; simp [h] at hv
  have hvA : v∈fullRealLineSpace A := by
    intro t
    let z (n : ℕ) : ℤ := ⌊t / r (σ n)⌋
    let c (n : ℕ) : ℝ := (z n : ℝ)*r (σ n)
    have hc1 (n : ℕ) : c n≤t :=
      (le_div_iff₀ (hr (σ n))).mp (Int.floor_le _)
    have hc2 (n : ℕ) : t-r (σ n)≤c n := by
      have h := (div_lt_iff₀ (hr (σ n))).mp (Int.lt_floor_add_one (t/r (σ n)))
      change t < ((z n : ℝ)+1)*r (σ n) at h
      dsimp only [c]
      linarith only [h, show ((z n : ℝ)+1)*r (σ n) = (z n : ℝ)*r (σ n)+r (σ n) by ring]
    have hRL : Tendsto (fun n => r (σ n)) atTop (𝓝 0) := hr0.comp hσ.tendsto_atTop
    have hLo : Tendsto (fun n => t-r (σ n)) atTop (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hRL
    have hc : Tendsto c atTop (𝓝 t) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hLo tendsto_const_nhds hc2 hc1
    have hlim : Tendsto (fun n => c n • u (σ n)) atTop (𝓝 (t • v)) := hc.smul hu
    apply hA.mem_of_tendsto hlim
    apply Eventually.of_forall
    intro n
    have hEq : c n • u (σ n) = z n • x (σ n) := by
      dsimp only [c,u]
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hr (σ n)).ne',mul_one,Int.cast_smul_eq_zsmul]
    rw [hEq]
    exact A.zsmul_mem (hxA (σ n)) _
  exact ⟨v,hv0,hvA⟩

/-- Thus a closed actual subgroup with no genuine real line is discrete
in its original inherited topology. -/
theorem closed_subgroup_discrete_of_zero_line_space (A : AddSubgroup V)
    (hA : IsClosed (A : Set V)) (hZero : fullRealLineSpace A=⊥) :
    DiscreteTopology A := by
  by_contra hn
  obtain ⟨v,hv,hmem⟩ := closed_nondiscrete_subgroup_has_actual_real_line A hA hn
  exact hv (by simpa [hZero] using hmem)

#print axioms full_real_line_space_subset
#print axioms actual_nondiscrete_subgroup_near_zero
#print axioms closed_nondiscrete_subgroup_has_actual_real_line
#print axioms closed_subgroup_discrete_of_zero_line_space
end CannasHarness.Smooth.Ch27ClosedLiftLattice

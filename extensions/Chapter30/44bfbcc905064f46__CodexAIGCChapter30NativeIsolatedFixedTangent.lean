import CannasHarness.CodexAIGCChapter30NativeFixedPointEquivariantChart

/-! Isolation of a genuine fixed point is equivalent to the absence
of nonzero tangent vectors fixed by the entire literal circle action. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The common fixed subspace of the actual linear tangent action. -/
def circleCommonFixedTangent (a : NativeCircleAction E M) (p : M) : Submodule ℝ E where
  carrier := {v | ∀ g : Circle, a.translateD g p v = v}
  zero_mem' g := (a.translateD g p).map_zero
  add_mem' := by
    intro v w hv hw g
    rw [(a.translateD g p).map_add,hv g,hw g]
  smul_mem' := by
    intro r v hv g
    rw [(a.translateD g p).map_smul,hv g]

theorem mem_circleCommonFixedTangent (a : NativeCircleAction E M) (p : M) (v : E) :
    v ∈ circleCommonFixedTangent a p ↔ ∀ g : Circle, a.translateD g p v = v := Iff.rfl

/-- In the genuine equivariant chart, the fixed locus is exactly the
intersection of the target with the actual common fixed subspace. -/
theorem NativeFixedPointEquivariantChart.fixed_iff_chart_mem {a : NativeCircleAction E M}
    {p x : M} (c : NativeFixedPointEquivariantChart a p) (hx : x ∈ c.chart.source) :
    x ∈ a.fixedLocus ↔ c.chart x ∈ circleCommonFixedTangent a p := by
  refine ⟨fun h g => ?_,fun h g => ?_⟩
  · rw [← c.equivariant g x hx,h g]
  · apply c.chart.injOn (c.stable_source g x hx) hx
    rw [c.equivariant g x hx]
    exact h g

theorem NativeFixedPointEquivariantChart.fixed_iff_chart_symm_mem {a : NativeCircleAction E M}
    {p : M} {y : E} (c : NativeFixedPointEquivariantChart a p) (hy : y ∈ c.chart.target) :
    c.chart.symm y ∈ a.fixedLocus ↔ y ∈ circleCommonFixedTangent a p := by
  simpa only [c.chart.right_inv hy] using c.fixed_iff_chart_mem (c.chart.map_target hy)

/-- Local model on an actual chart: its fixed tangent subspace is
trivial exactly when the center is isolated among actual fixed points. -/
theorem NativeFixedPointEquivariantChart.fixed_isolated_iff {a : NativeCircleAction E M}
    {p : M} (c : NativeFixedPointEquivariantChart a p) :
    (∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p) ↔ circleCommonFixedTangent a p = ⊥ := by
  refine ⟨?_,?_⟩
  · intro h
    let S : Set M := {x | x ∈ a.fixedLocus → x = p}
    have hS : S ∈ 𝓝 p := h
    have hzero : c.chart.symm (0 : E) = p := by
      rw [← c.center_zero,c.chart.left_inv c.center_mem]
    have hpre : c.chart.symm ⁻¹' S ∈ 𝓝 (0 : E) := by
      apply (c.chart.continuousAt_symm c.zero_mem_target).preimage_mem_nhds
      rw [hzero]
      exact hS
    have hboth : c.chart.target ∩ c.chart.symm ⁻¹' S ∈ 𝓝 (0 : E) :=
      inter_mem (c.chart.open_target.mem_nhds c.zero_mem_target) hpre
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hboth
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    by_contra hne
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hne
    let t := r / (2 * ‖v‖)
    have ht : 0 < t := by dsimp [t]; positivity
    have hsmall : t • v ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
      have hEq : t * ‖v‖ = r/2 := by
        dsimp [t]
        field_simp
      rw [hEq]
      linarith
    have hI := hs hsmall
    have hfix : c.chart.symm (t • v) ∈ a.fixedLocus :=
      (c.fixed_iff_chart_symm_mem hI.1).2 ((circleCommonFixedTangent a p).smul_mem t hv)
    have hP : c.chart.symm (t • v) = p := hI.2 hfix
    have hV : t • v = 0 := by
      rw [← c.chart.right_inv hI.1,hP,c.center_zero]
    exact hne ((smul_eq_zero.mp hV).resolve_left ht.ne')
  · intro h
    filter_upwards [c.chart.open_source.mem_nhds c.center_mem] with x hx hfix
    have hv := (c.fixed_iff_chart_mem hx).1 hfix
    rw [h,Submodule.mem_bot] at hv
    exact c.chart.injOn hx c.center_mem (hv.trans c.center_zero.symm)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

theorem native_circleFixed_isolated_iff_no_fixed_tangent (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    (∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p) ↔ circleCommonFixedTangent a p = ⊥ :=
  (nativeFixedPointEquivariantChart a hp).fixed_isolated_iff

end CannasHarness.Smooth.NativeCartanExcision

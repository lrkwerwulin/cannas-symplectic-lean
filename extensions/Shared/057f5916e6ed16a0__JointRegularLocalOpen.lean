import CannasHarness.JointRegularCoordinate
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
noncomputable section
open Set Function Filter ChartedSpace
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27JointRegularLocalOpen

open Ch27JointRegularCoordinate

variable {E W M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- At a full-rank point, an arbitrary open neighborhood maps onto
a neighborhood of its value. Only the given point must be regular. -/
theorem manifold_joint_locally_open
    (F : M → W) (hF : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,W) ∞ F) (p : M)
    (D : E →L[ℝ] W) (hD : Surjective D)
    (dF : HasFDerivAt (F ∘ (chartAt E p).symm) D (chartAt E p p))
    (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    F '' U ∈ 𝓝 (F p) := by
  letI := FiniteDimensional.complete ℝ E
  let κ := chartAt E p
  have hp : p ∈ κ.source := mem_chart_source E p
  let f : E → W := F ∘ κ.symm
  have hf : ContDiffOn ℝ ∞ f κ.target :=
    (hF.comp_contMDiffOn contMDiffOn_chart_symm).contDiffOn
  obtain ⟨e,R,he,_heU,he0,hR,heq⟩ :=
    joint_open_linear_coordinate f κ.target κ.open_target (κ p) (κ.map_source hp) hf D dF hD
  let g := κ.trans e
  have hpg : p ∈ g.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hp,he⟩
  have hg0 : g p = 0 := he0
  have hg (q : M) (hq : q ∈ g.source) : D (g q) = F q - F p := by
    rw [OpenPartialHomeomorph.trans_source] at hq
    have h := heq (κ q) hq.2
    change D (g q) = F (κ.symm (κ q)) - F (κ.symm (κ p)) at h
    rwa [κ.left_inv hq.1, κ.left_inv hp] at h
  let k : W → E := fun w ↦ R (w-F p)
  have hk : Continuous k := R.continuous.comp (continuous_id.sub continuous_const)
  have hk0 : k (F p) = g p := by simp [k,hg0]
  let V := g.target ∩ g.symm ⁻¹' U
  have hv : IsOpen V := g.symm.isOpen_inter_preimage hU
  have hvp : g p ∈ V := ⟨g.map_source hpg,by simpa only [mem_preimage,g.left_inv hpg] using hpU⟩
  have hn : k ⁻¹' V ∈ 𝓝 (F p) := (hv.preimage hk).mem_nhds (by
    change k (F p) ∈ V
    rwa [hk0])
  apply mem_of_superset hn
  intro w hw
  have hw' : k w ∈ V := hw
  refine ⟨g.symm (k w),hw'.2,?_⟩
  have h := hg _ (g.map_target hw'.1)
  rw [g.right_inv hw'.1] at h
  have hr : D (k w) = w-F p :=
    congrArg (fun t : W →L[ℝ] W ↦ t (w-F p)) hR
  rw [hr] at h
  have hh := congrArg (fun s : W ↦ s + F p) h.symm
  simpa only [sub_add_cancel] using hh

end CannasHarness.Smooth.Ch27JointRegularLocalOpen

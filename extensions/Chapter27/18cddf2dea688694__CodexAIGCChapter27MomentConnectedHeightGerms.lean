import CannasHarness.CodexAIGCChapter27MomentHeightSideGerms
import Mathlib.Topology.Connected.Clopen

open Set Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentConnectedHeightGerms

open Ch27MomentHeightSideGerms Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open CannasHarness.Chapter27LocalHeightSigns

private theorem locallyConstantProp_on_preconnected {M : Type*} [TopologicalSpace M]
    {C : Set M} (hC : IsPreconnected C) (P : M → Prop)
    (hloc : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ C → (P y ↔ P x))
    {x y : M} (hx : x ∈ C) (hy : y ∈ C) : (P y ↔ P x) := by
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC
  let s : Set C := {z | P z.val}
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U,ho,hmem,hU⟩ := hloc q.val q.property
    refine mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds hmem) ?_
    intro z hz
    exact (hU z.val hz z.property).mpr hq
  have hc : IsClosed s := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    obtain ⟨U,ho,hmem,hU⟩ := hloc q.val q.property
    refine mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds hmem) ?_
    intro z hz hp
    exact hq ((hU z.val hz z.property).mp hp)
  have h : IsClopen s := ⟨hc,ho⟩
  change (⟨y,hy⟩ : C) ∈ s ↔ (⟨x,hx⟩ : C) ∈ s
  rcases isClopen_iff.mp h with h | h <;> rw [h] <;> simp

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- No assumption that an entire level is connected: each preconnected set
contained in one actual moment-level has constant intrinsic rise/fall flags. -/
theorem actualMomentComponent_intrinsicSides_constantOnPreconnectedLevel (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (c : ℝ) (C : Set M), C ⊆ H ⁻¹' {c} → IsPreconnected C →
        ∀ x ∈ C, ∀ y ∈ C,
          (HasLocalRight H y ↔ HasLocalRight H x) ∧
          (HasLocalLeft H y ↔ HasLocalLeft H x) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X
  dsimp only
  intro c C hsub hc x hx y hy
  let H : M → ℝ := fun q ↦ μ q X
  have hh (p : M) (hp : p ∈ C) : H p = c := hsub hp
  have localOnC (p : M) (hp : p ∈ C) :
      ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ U, q ∈ C →
        (HasLocalRight H q ↔ HasLocalRight H p) ∧
        (HasLocalLeft H q ↔ HasLocalLeft H p) := by
    obtain ⟨U,ho,hpu,hU⟩ := actualMomentComponent_intrinsicSides_localOnLevel n ψ w μ hm hψ X p
    exact ⟨U,ho,hpu,fun q hqU hqC ↦ hU q hqU ((hh q hqC).trans (hh p hp).symm)⟩
  constructor
  · refine locallyConstantProp_on_preconnected hc (HasLocalRight H) (fun p hp ↦ ?_) hx hy
    obtain ⟨U,ho,hpU,hU⟩ := localOnC p hp
    exact ⟨U,ho,hpU,fun q hq hqc ↦ (hU q hq hqc).1⟩
  · refine locallyConstantProp_on_preconnected hc (HasLocalLeft H) (fun p hp ↦ ?_) hx hy
    obtain ⟨U,ho,hpU,hU⟩ := localOnC p hp
    exact ⟨U,ho,hpU,fun q hq hqc ↦ (hU q hq hqc).2⟩

end CannasHarness.Smooth.Ch27MomentConnectedHeightGerms

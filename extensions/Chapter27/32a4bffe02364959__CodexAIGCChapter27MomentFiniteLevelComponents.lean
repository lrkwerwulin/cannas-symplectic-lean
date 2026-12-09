import CannasHarness.CodexAIGCChapter27MomentHeightBoxAll
import Mathlib.Topology.Connected.Clopen

open Set
open scoped Manifold ContDiff Topology

namespace CannasHarness.Smooth.Ch27MomentFiniteLevelComponents

variable {Y : Type*} [TopologicalSpace Y]

/-- Compactness and preconnected local slices suffice for a finite set of
component representatives, without assuming the compact set is preconnected. -/
theorem compact_finite_component_representatives {C : Set Y} (hc : IsCompact C)
    (hlocal : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ C)) :
    ∃ s : Finset C, ∀ x ∈ C,
      ∃ p ∈ s, connectedComponentIn C x = connectedComponentIn C p.val := by
  classical
  have hlocal' (x : C) : ∃ U, IsOpen U ∧ x.val ∈ U ∧ IsPreconnected (U ∩ C) :=
    hlocal x.val x.property
  choose U ho hmem hpre using hlocal'
  have hcover : C ⊆ ⋃ p : C, U p := fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hcover
  refine ⟨s,fun x hx ↦ ?_⟩
  obtain ⟨p,hps,hxp⟩ := mem_iUnion₂.mp (hs hx)
  have hin : x ∈ connectedComponentIn C p.val :=
    (hpre p).subset_connectedComponentIn ⟨hmem p,p.property⟩ inter_subset_right ⟨hxp,hx⟩
  exact ⟨p,hps,(connectedComponentIn_eq hin).symm⟩

theorem compact_finite_component_sets {C : Set Y} (hc : IsCompact C)
    (hlocal : ∀ x ∈ C, ∃ U, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ C)) :
    (Set.range (fun p : C ↦ connectedComponentIn C p.val)).Finite := by
  obtain ⟨s,hs⟩ := compact_finite_component_representatives hc hlocal
  refine ((s.finite_toSet).image (fun p : C ↦ connectedComponentIn C p.val)).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hps,he⟩ := hs x.val x.property
  exact ⟨p,hps,he.symm⟩

theorem compact_componentIn {C : Set Y} (hc : IsCompact C) {p : Y} (hp : p ∈ C) :
    IsCompact (connectedComponentIn C p) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hc
  rw [connectedComponentIn_eq_image hp]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

open Ch27MomentHeightBoxAll Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- A compact level of an actual scalar moment component has finitely many
connected components. Each component is compact. -/
theorem actualMomentComponent_compactLevel_finite_components (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (_hm : IsMomentMap ψ w μ) (_hψ : ψ.IsSymplectic w) (X : TorusVector n),
      let H : M → ℝ := fun q ↦ μ q X
      ∀ (c : ℝ) (_hc : IsCompact (H ⁻¹' {c})),
        (Set.range (fun p : H ⁻¹' {c} ↦ connectedComponentIn (H ⁻¹' {c}) p.val)).Finite ∧
        ∀ p ∈ H ⁻¹' {c}, IsCompact (connectedComponentIn (H ⁻¹' {c}) p) := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm hψ X
  dsimp only
  intro c hc
  let H := fun q : M ↦ μ q X
  let C := H ⁻¹' {c}
  have hh (q : M) (hq : q ∈ C) : H q = c := hq
  refine ⟨compact_finite_component_sets hc ?_,fun q hq ↦ compact_componentIn hc hq⟩
  intro p hp
  obtain ⟨U,r,pos,neg,hr,hU,hpU,hsub,hpc,himg,hsec,hslice⟩ :=
    actualMomentComponent_every_point_has_height_box n ψ w μ hm hψ X p univ isOpen_univ (mem_univ _)
  exact ⟨U,hU,hpU,IsPathConnected.isConnected (hslice c ⟨p,hpU,hh p hp⟩) |>.isPreconnected⟩

end CannasHarness.Smooth.Ch27MomentFiniteLevelComponents

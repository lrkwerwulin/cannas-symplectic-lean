import CannasHarness.Chapter30MarkedRestrictedEndpointComparison

/-! The actual underlying equivalence between the old open sets is
retained when its two ambient maps are known smooth. This adapter
allows the source and target model spaces to differ. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

private theorem marked_open_subtype_smooth_codomain
    {U : Opens X} {V : Opens Y} {f : U → V}
    (h : ContMDiff IX IY ∞ ((Subtype.val : V → Y) ∘ f)) :
    ContMDiff IX IY ∞ f := by
  intro p
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp IX IY ∞) f univ p
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp IX IY ∞) f univ p).mp (h p)

def markedOpenNativeSmoothDiffeomorph
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ ∞ d d.source)
    (hB : ContDiffOn ℝ ∞ d.symm d.target) :
    Diffeomorph IX IY (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) ∞ := by
  let U := markedComparisonSourceOpens d
  let V := markedComparisonTargetOpens d
  let hE : U ≃ V := d.toHomeomorphSourceTarget.toEquiv
  have hFS : ContMDiff IX IY ∞ ((Subtype.val : V → Y) ∘ hE) := by
    intro p
    have hAt : ContDiffAt ℝ ∞ d (p : X) :=
      (hF p p.property).contDiffAt (d.open_source.mem_nhds p.property)
    exact (contMDiffAt_subtype_iff (U := U) (x := p)).2 hAt.contMDiffAt
  have hBS : ContMDiff IY IX ∞ ((Subtype.val : U → X) ∘ hE.symm) := by
    intro q
    have hAt : ContDiffAt ℝ ∞ d.symm (q : Y) :=
      (hB q q.property).contDiffAt (d.open_target.mem_nhds q.property)
    exact (contMDiffAt_subtype_iff (U := V) (x := q)).2 hAt.contMDiffAt
  exact ⟨hE,marked_open_subtype_smooth_codomain hFS,marked_open_subtype_smooth_codomain hBS⟩

theorem markedOpenNativeSmoothDiffeomorph_toEquiv
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ ∞ d d.source)
    (hB : ContDiffOn ℝ ∞ d.symm d.target) :
    (markedOpenNativeSmoothDiffeomorph d hF hB).toEquiv = d.toHomeomorphSourceTarget.toEquiv :=
  rfl

theorem markedOpenNativeSmoothDiffeomorph_forward
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ ∞ d d.source)
    (hB : ContDiffOn ℝ ∞ d.symm d.target) (p : markedComparisonSourceOpens d) :
    ((markedOpenNativeSmoothDiffeomorph d hF hB p : markedComparisonTargetOpens d) : Y) = d p :=
  rfl

theorem markedOpenNativeSmoothDiffeomorph_reverse
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ ∞ d d.source)
    (hB : ContDiffOn ℝ ∞ d.symm d.target) (q : markedComparisonTargetOpens d) :
    (((markedOpenNativeSmoothDiffeomorph d hF hB).symm q : markedComparisonSourceOpens d) : X) =
      d.symm q :=
  rfl

theorem marked_affine_endpoint_smooth
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (hT : Φ.target ⊆ e.source) (he : ContDiffOn ℝ ∞ e e.source)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (hΦ : ContDiffOn ℝ ∞ Φ Φ.source)
    (hΦi : ContDiffOn ℝ ∞ Φ.symm Φ.target) :
    let d := markedAffineEndpointComposition e Φ
    ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target := by
  let d := markedAffineEndpointComposition e Φ
  obtain ⟨hS,hU⟩ := marked_affine_endpoint_domains e Φ hT
  have hMap : MapsTo Φ Φ.source e.source := fun _ hp => hT (Φ.map_source hp)
  have hImage : e '' Φ.target ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (hT hp)
  have hBack : MapsTo e.symm (e '' Φ.target) Φ.target := by
    rintro _ ⟨p,hp,rfl⟩
    rw [e.left_inv (hT hp)]
    exact hp
  change ContDiffOn ℝ ∞ d d.source ∧ ContDiffOn ℝ ∞ d.symm d.target
  constructor
  · rw [hS,marked_affine_endpoint_forward_value]
    exact he.comp hΦ hMap
  · rw [hU,marked_affine_endpoint_inverse_value]
    exact hΦi.comp (hei.mono hImage) hBack

end Cannas.ActualCoisotropicAffine

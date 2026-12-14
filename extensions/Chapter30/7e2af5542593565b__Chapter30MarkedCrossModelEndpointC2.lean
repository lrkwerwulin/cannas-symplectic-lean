import CannasHarness.Chapter30MarkedRestrictedEndpointComparison

/-! Degree two for the original restricted affine-endpoint comparison
across two possibly different model spaces, on exactly the old opens
and with exactly the old underlying inverse functions. -/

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

theorem marked_affine_endpoint_C2
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (hT : Φ.target ⊆ e.source)
    (he : ContDiffOn ℝ ∞ e e.source) (hei : ContDiffOn ℝ ∞ e.symm e.target)
    (hΦ : ContDiffOn ℝ 2 Φ Φ.source) (hΦi : ContDiffOn ℝ 2 Φ.symm Φ.target) :
    let d := markedAffineEndpointComposition e Φ
    ContDiffOn ℝ 2 d d.source ∧ ContDiffOn ℝ 2 d.symm d.target := by
  let d := markedAffineEndpointComposition e Φ
  obtain ⟨hS,hU⟩ := marked_affine_endpoint_domains e Φ hT
  have hMap : MapsTo Φ Φ.source e.source := fun _ hp => hT (Φ.map_source hp)
  have hImage : e '' Φ.target ⊆ e.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact e.map_source (hT hp)
  have hBack : MapsTo e.symm (e '' Φ.target) Φ.target := by
    rintro _ ⟨p,hp,rfl⟩
    exact (e.left_inv (hT hp)).symm ▸ hp
  have hOrder : (2 : ℕ∞ω) ≤ ∞ :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have he₂ : ContDiffOn ℝ 2 e e.source := he.of_le hOrder
  have hei₂ : ContDiffOn ℝ 2 e.symm e.target := hei.of_le hOrder
  change ContDiffOn ℝ 2 d d.source ∧ ContDiffOn ℝ 2 d.symm d.target
  change ContDiffOn ℝ 2 (markedAffineEndpointComposition e Φ) d.source ∧
    ContDiffOn ℝ 2 (markedAffineEndpointComposition e Φ).symm d.target
  rw [show d.source = Φ.source from hS, show d.target = e '' Φ.target from hU,
    marked_affine_endpoint_forward_value,marked_affine_endpoint_inverse_value]
  exact ⟨he₂.comp hΦ hMap,hΦi.comp (hei₂.mono hImage) hBack⟩

private theorem marked_cross_open_codomain_C2
    {U : Opens X} {V : Opens Y} {f : U → V}
    (h : ContMDiff IX IY 2 ((Subtype.val : V → Y) ∘ f)) :
    ContMDiff IX IY 2 f := by
  intro x
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp IX IY 2) f univ x
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp IX IY 2) f univ x).mp (h x)

/-- A native C² diffeomorphism using the exact source-to-target equivalence
already underlying the comparison, not a replacement for its inverse. -/
def markedComparisonNativeC2
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ 2 d d.source)
    (hB : ContDiffOn ℝ 2 d.symm d.target) :
    Diffeomorph IX IY (markedComparisonSourceOpens d) (markedComparisonTargetOpens d) 2 := by
  let U := markedComparisonSourceOpens d
  let V := markedComparisonTargetOpens d
  let hE : U ≃ V := d.toHomeomorphSourceTarget.toEquiv
  have hFC : ContMDiff IX IY 2 ((Subtype.val : V → Y) ∘ hE) := by
    intro p
    have hAt : ContDiffAt ℝ 2 d (p : X) :=
      (hF p p.property).contDiffAt (d.open_source.mem_nhds p.property)
    exact (contMDiffAt_subtype_iff (U := U) (x := p)).2 hAt.contMDiffAt
  have hBC : ContMDiff IY IX 2 ((Subtype.val : U → X) ∘ hE.symm) := by
    intro q
    have hAt : ContDiffAt ℝ 2 d.symm (q : Y) :=
      (hB q q.property).contDiffAt (d.open_target.mem_nhds q.property)
    exact (contMDiffAt_subtype_iff (U := V) (x := q)).2 hAt.contMDiffAt
  exact ⟨hE,marked_cross_open_codomain_C2 hFC,marked_cross_open_codomain_C2 hBC⟩

theorem markedComparisonNativeC2_forward
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ 2 d d.source)
    (hB : ContDiffOn ℝ 2 d.symm d.target) (p : markedComparisonSourceOpens d) :
    ((markedComparisonNativeC2 d hF hB p : markedComparisonTargetOpens d) : Y) = d p :=
  rfl

theorem markedComparisonNativeC2_inverse
    (d : OpenPartialHomeomorph X Y) (hF : ContDiffOn ℝ 2 d d.source)
    (hB : ContDiffOn ℝ 2 d.symm d.target) (q : markedComparisonTargetOpens d) :
    (((markedComparisonNativeC2 d hF hB).symm q : markedComparisonSourceOpens d) : X) = d.symm q :=
  rfl

end Cannas.ActualCoisotropicAffine

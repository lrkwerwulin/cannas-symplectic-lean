import CannasHarness.Chapter30MarkedActualSignedEndpointC1
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Compose a true local signed endpoint with the original
cross-model affine comparison, restricted exactly to the
endpoint target. This passage keeps both actual open sets and
both ambient values, and gives a native degree-one diffeomorphism. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 410000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function TopologicalSpace
open scoped ContDiff Manifold Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "IX" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

def markedAffineEndpointComposition (e : OpenPartialHomeomorph X Y)
    (Φ : OpenPartialHomeomorph X X) : OpenPartialHomeomorph X Y :=
  Φ.trans (e.restrOpen Φ.target Φ.open_target)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem marked_affine_endpoint_domains
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (hT : Φ.target ⊆ e.source) :
    (markedAffineEndpointComposition e Φ).source = Φ.source ∧
    (markedAffineEndpointComposition e Φ).target = e '' Φ.target := by
  let d := e.restrOpen Φ.target Φ.open_target
  have hd : d.source = Φ.target := by
    change (e.restrOpen Φ.target Φ.open_target).source = _
    rw [OpenPartialHomeomorph.restrOpen_source,inter_eq_right.mpr hT]
  constructor
  · change (Φ.trans d).source = _
    rw [OpenPartialHomeomorph.trans_source,hd]
    exact inter_eq_left.mpr (fun _ hp => Φ.map_source hp)
  · change (Φ.trans d).target = _
    rw [OpenPartialHomeomorph.trans_target'',hd,inter_self]
    rfl

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem marked_affine_endpoint_forward_value (e : OpenPartialHomeomorph X Y)
    (Φ : OpenPartialHomeomorph X X) :
    (markedAffineEndpointComposition e Φ : X → Y) = e ∘ Φ :=
  rfl

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem marked_affine_endpoint_inverse_value (e : OpenPartialHomeomorph X Y)
    (Φ : OpenPartialHomeomorph X X) :
    ((markedAffineEndpointComposition e Φ).symm : Y → X) = Φ.symm ∘ e.symm :=
  rfl

theorem marked_affine_endpoint_C1
    (e : OpenPartialHomeomorph X Y) (Φ : OpenPartialHomeomorph X X)
    (hT : Φ.target ⊆ e.source)
    (he : ContDiffOn ℝ 1 e e.source) (hei : ContDiffOn ℝ 1 e.symm e.target)
    (hΦ : ContDiffOn ℝ 1 Φ Φ.source) (hΦi : ContDiffOn ℝ 1 Φ.symm Φ.target) :
    let d := markedAffineEndpointComposition e Φ
    ContDiffOn ℝ 1 d d.source ∧ ContDiffOn ℝ 1 d.symm d.target := by
  let d := markedAffineEndpointComposition e Φ
  have hD := marked_affine_endpoint_domains e Φ hT
  have hF : MapsTo Φ Φ.source e.source := fun _ hp => hT (Φ.map_source hp)
  have hY : e '' Φ.target ⊆ e.target := by
    rintro _ ⟨q,hq,rfl⟩
    exact e.map_source (hT hq)
  have hB : MapsTo e.symm (e '' Φ.target) Φ.target := by
    rintro _ ⟨q,hq,rfl⟩
    rw [e.left_inv (hT hq)]
    exact hq
  change ContDiffOn ℝ 1 d d.source ∧ ContDiffOn ℝ 1 d.symm d.target
  constructor
  · rw [hD.1,marked_affine_endpoint_forward_value]
    exact he.comp hΦ hF
  · rw [hD.2,marked_affine_endpoint_inverse_value]
    exact hΦi.comp (hei.mono hY) hB

def markedComparisonSourceOpens (e : OpenPartialHomeomorph X Y) : Opens X :=
  ⟨e.source,e.open_source⟩

def markedComparisonTargetOpens (e : OpenPartialHomeomorph X Y) : Opens Y :=
  ⟨e.target,e.open_target⟩

private theorem marked_cross_open_codomain_C1
    {U : Opens X} {V : Opens Y} {f : U → V}
    (h : ContMDiff IX IY 1 ((Subtype.val : V → Y) ∘ f)) :
    ContMDiff IX IY 1 f := by
  intro x
  change ChartedSpace.LiftPropWithinAt (ContDiffWithinAtProp IX IY 1) f univ x
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp IX IY 1) f univ x).mp (h x)

/-- Actual cross-model native degree one, with the same subtypes
as the original composed open partial homeomorphism. -/
def markedComparisonNativeC1
    (e : OpenPartialHomeomorph X Y) (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target) :
    Diffeomorph IX IY (markedComparisonSourceOpens e) (markedComparisonTargetOpens e) 1 := by
  let U := markedComparisonSourceOpens e
  let V := markedComparisonTargetOpens e
  let hE : U ≃ V := e.toHomeomorphSourceTarget.toEquiv
  have hFC : ContMDiff IX IY 1 ((Subtype.val : V → Y) ∘ hE) := by
    intro p
    have hAt : ContDiffAt ℝ 1 e (p : X) :=
      (he p p.property).contDiffAt (e.open_source.mem_nhds p.property)
    exact (contMDiffAt_subtype_iff (U := U) (x := p)).2 hAt.contMDiffAt
  have hGC : ContMDiff IY IX 1 ((Subtype.val : U → X) ∘ hE.symm) := by
    intro q
    have hAt : ContDiffAt ℝ 1 e.symm (q : Y) :=
      (hi q q.property).contDiffAt (e.open_target.mem_nhds q.property)
    exact (contMDiffAt_subtype_iff (U := V) (x := q)).2 hAt.contMDiffAt
  exact ⟨hE,marked_cross_open_codomain_C1 hFC,marked_cross_open_codomain_C1 hGC⟩

theorem markedComparisonNativeC1_forward
    (e : OpenPartialHomeomorph X Y) (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target) (p : markedComparisonSourceOpens e) :
    ((markedComparisonNativeC1 e he hi p : markedComparisonTargetOpens e) : Y) = e p :=
  rfl

theorem markedComparisonNativeC1_inverse
    (e : OpenPartialHomeomorph X Y) (he : ContDiffOn ℝ 1 e e.source)
    (hi : ContDiffOn ℝ 1 e.symm e.target) (q : markedComparisonTargetOpens e) :
    (((markedComparisonNativeC1 e he hi).symm q : markedComparisonSourceOpens e) : X) = e.symm q :=
  rfl

end Cannas.ActualCoisotropicAffine

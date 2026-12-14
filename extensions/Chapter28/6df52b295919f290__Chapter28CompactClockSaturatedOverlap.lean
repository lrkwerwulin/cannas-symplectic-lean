import CannasHarness.Chapter28NativeClockSaturatedInverseReadout
import Mathlib.Topology.ContinuousOn

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology

variable {G W₁ W₂ N : Type*} [AddCommGroup G] [TopologicalSpace G]
  [PseudoMetricSpace W₁] [Zero W₁] [PseudoMetricSpace W₂] [Zero W₂]
  [TopologicalSpace N] [AddAction G N]
  {r₁ r₂ : N} {σ₁ : W₁ → N} {σ₂ : W₂ → N} {ε₁ ε₂ : ℝ}
  (B₁ : CompactClockSaturatedProduct (G:=G) r₁ σ₁ ε₁)
  (B₂ : CompactClockSaturatedProduct (G:=G) r₂ σ₂ ε₂)

/-- On its actual disk the original section is the zero-phase slice
of the existing saturated chart. -/
theorem clockSaturated_zeroPhase_apply (w : B₁.diskOpen) :
    (B₁.homeomorph ((0:G),w) : N) = σ₁ w.1 :=
  (B₁.homeomorph_apply ((0:G),w)).trans (zero_vadd G _)

private theorem clockSaturated_slice_continuous :
    Continuous (fun w : B₁.diskOpen => σ₁ w.1) := by
  have h : Continuous (fun w : B₁.diskOpen => (B₁.homeomorph ((0:G),w) : N)) :=
    continuous_subtype_val.comp (B₁.homeomorph.continuous.comp (continuous_const.prodMk continuous_id))
  exact h.congr (clockSaturated_zeroPhase_apply B₁)

private theorem clockSaturatedOverlap_isOpen :
    IsOpen (Metric.ball (0:W₁) B₁.radius ∩ σ₁ ⁻¹' (B₂.imageOpen : Set N)) := by
  have h : ContinuousOn σ₁ (Metric.ball (0:W₁) B₁.radius) :=
    continuousOn_iff_continuous_restrict.mpr (clockSaturated_slice_continuous B₁)
  exact h.isOpen_inter_preimage Metric.isOpen_ball B₂.open_image

/-- This is the full transverse cut for the true overlap on these
two existing original saturated windows. It is not a prior shrink
or an overlap defined by an external orbit space. -/
abbrev clockSaturatedOverlapDisk : TopologicalSpace.Opens W₁ :=
  ⟨Metric.ball (0:W₁) B₁.radius ∩ σ₁ ⁻¹' (B₂.imageOpen : Set N),
    clockSaturatedOverlap_isOpen B₁ B₂⟩

abbrev clockSaturatedOverlap_diskInclusion
    (w : clockSaturatedOverlapDisk B₁ B₂) : B₁.diskOpen :=
  ⟨w.1,w.2.1⟩

/-- Membership in the actual common image is independent of the full
phase, for every point of the first old disk, including all boundary
positions of the overlap within that disk. -/
theorem clockSaturatedOverlap_mem_iff (a : G) (w : B₁.diskOpen) :
    (B₁.homeomorph (a,w) : N) ∈ B₂.imageOpen ↔ (w:W₁) ∈ clockSaturatedOverlapDisk B₁ B₂ := by
  rw [B₁.homeomorph_apply]
  exact (B₂.saturated a (σ₁ w.1)).trans
    ⟨fun h => ⟨w.property,h⟩,fun h => h.2⟩

/-- The zero-phase section lies literally in the second original
image on the common transverse cut. -/
abbrev clockSaturatedOverlap_section
    (w : clockSaturatedOverlapDisk B₁ B₂) : B₂.imageOpen :=
  ⟨σ₁ w.1,w.2.2⟩

/-- An arbitrary point of the full true overlap, read as a point of
the second old open image, with no restriction on the phase. -/
abbrev clockSaturatedOverlap_point (a : G)
    (w : clockSaturatedOverlapDisk B₁ B₂) : B₂.imageOpen :=
  ⟨(B₁.homeomorph (a,clockSaturatedOverlap_diskInclusion B₁ B₂ w) : N),
    (clockSaturatedOverlap_mem_iff B₁ B₂ a (clockSaturatedOverlap_diskInclusion B₁ B₂ w)).mpr w.2⟩

/-- This is all of the actual common open image, not only a chart
patch of the intersection chosen to contain one trajectory. -/
theorem clockSaturatedOverlap_range :
    range (fun x : G × clockSaturatedOverlapDisk B₁ B₂ =>
      (clockSaturatedOverlap_point B₁ B₂ x.1 x.2 : N)) =
      (B₁.imageOpen : Set N) ∩ (B₂.imageOpen : Set N) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(B₁.homeomorph (x.1,clockSaturatedOverlap_diskInclusion B₁ B₂ x.2)).2,
      (clockSaturatedOverlap_point B₁ B₂ x.1 x.2).2⟩
  · intro hy
    let y₁ : B₁.imageOpen := ⟨y,hy.1⟩
    let x := B₁.homeomorph.symm y₁
    have hval : (B₁.homeomorph x : N) = y := congrArg Subtype.val (B₁.homeomorph.apply_symm_apply y₁)
    have hx : x.2.1 ∈ clockSaturatedOverlapDisk B₁ B₂ :=
      (clockSaturatedOverlap_mem_iff B₁ B₂ x.1 x.2).mp (hval.symm ▸ hy.2)
    exact ⟨(x.1,⟨x.2.1,hx⟩),hval⟩

/-- The phase shift and second disk coordinate are read by the
genuine old inverse evaluated at the literal first section point. -/
def clockSaturatedOverlap_parameters
    (w : clockSaturatedOverlapDisk B₁ B₂) : G × B₂.diskOpen :=
  B₂.homeomorph.symm (clockSaturatedOverlap_section B₁ B₂ w)

abbrev clockSaturatedOverlap_phase (w : clockSaturatedOverlapDisk B₁ B₂) : G :=
  (clockSaturatedOverlap_parameters B₁ B₂ w).1

theorem clockSaturatedOverlap_parameters_realize (w : clockSaturatedOverlapDisk B₁ B₂) :
    let x := clockSaturatedOverlap_parameters B₁ B₂ w
    x.1 +ᵥ σ₂ x.2.1 = σ₁ w.1 := by
  let y := clockSaturatedOverlap_section B₁ B₂ w
  let x := clockSaturatedOverlap_parameters B₁ B₂ w
  exact (B₂.homeomorph_apply x).symm.trans (congrArg Subtype.val (B₂.homeomorph.apply_symm_apply y))

/-- The transverse representative really lies in the converse full
overlap: translation back to the second section remains in the first
original saturated image. -/
def clockSaturatedOverlap_transverse
    (w : clockSaturatedOverlapDisk B₁ B₂) : clockSaturatedOverlapDisk B₂ B₁ := by
  let x := clockSaturatedOverlap_parameters B₁ B₂ w
  refine ⟨x.2.1,x.2.2,?_⟩
  apply (B₁.saturated x.1 (σ₂ x.2.1)).mp
  rw [show x.1 +ᵥ σ₂ x.2.1 = σ₁ w.1 from clockSaturatedOverlap_parameters_realize B₁ B₂ w]
  exact ⟨((0:G),clockSaturatedOverlap_diskInclusion B₁ B₂ w),zero_vadd G _⟩

/-- On the entire overlap the actual inverse reads a shift of the
full phase, with no phase dependence in its transverse coordinate. -/
theorem clockSaturatedOverlap_readout (a : G) (w : clockSaturatedOverlapDisk B₁ B₂) :
    B₂.homeomorph.symm (clockSaturatedOverlap_point B₁ B₂ a w) =
    (a + clockSaturatedOverlap_phase B₁ B₂ w,
      clockSaturatedOverlap_diskInclusion B₂ B₁ (clockSaturatedOverlap_transverse B₁ B₂ w)) := by
  let x := clockSaturatedOverlap_parameters B₁ B₂ w
  let y := clockSaturatedOverlap_point B₁ B₂ a w
  let v : G × B₂.diskOpen := (a+x.1,x.2)
  have hv : (B₂.homeomorph v : N) = (y:N) := by
    calc
      (B₂.homeomorph v : N) = (a+x.1) +ᵥ σ₂ x.2.1 := B₂.homeomorph_apply v
      _ = a +ᵥ (x.1 +ᵥ σ₂ x.2.1) := add_vadd _ _ _
      _ = a +ᵥ σ₁ w.1 :=
        congrArg (fun k : N => a +ᵥ k) (clockSaturatedOverlap_parameters_realize B₁ B₂ w)
      _ = (y:N) := (B₁.homeomorph_apply (a,clockSaturatedOverlap_diskInclusion B₁ B₂ w)).symm
  have hh : B₂.homeomorph v = y := Subtype.ext hv
  change B₂.homeomorph.symm y = v
  exact (congrArg B₂.homeomorph.symm hh).symm.trans (B₂.homeomorph.symm_apply_apply v)

/-- Reversing the same pair of original windows inverts the actual
transverse readout and cancels the exact phase shift in the same
phase group, with no choice of a real lift. -/
theorem clockSaturatedOverlap_reverse (w : clockSaturatedOverlapDisk B₁ B₂) :
    let v := clockSaturatedOverlap_transverse B₁ B₂ w
    clockSaturatedOverlap_transverse B₂ B₁ v = w ∧
      clockSaturatedOverlap_phase B₁ B₂ w + clockSaturatedOverlap_phase B₂ B₁ v = 0 := by
  let v := clockSaturatedOverlap_transverse B₁ B₂ w
  let a := clockSaturatedOverlap_phase B₁ B₂ w
  let y := clockSaturatedOverlap_point B₂ B₁ a v
  let x : G × B₁.diskOpen := (0,clockSaturatedOverlap_diskInclusion B₁ B₂ w)
  have hy : (y:N) = σ₁ w.1 :=
    (B₂.homeomorph_apply (a,clockSaturatedOverlap_diskInclusion B₂ B₁ v)).trans
      (clockSaturatedOverlap_parameters_realize B₁ B₂ w)
  have hY : y = B₁.homeomorph x := Subtype.ext
    (hy.trans (clockSaturated_zeroPhase_apply B₁ (clockSaturatedOverlap_diskInclusion B₁ B₂ w)).symm)
  have hX : B₁.homeomorph.symm y = x :=
    (congrArg B₁.homeomorph.symm hY).trans (B₁.homeomorph.symm_apply_apply x)
  have h := (clockSaturatedOverlap_readout B₂ B₁ a v).symm.trans hX
  change clockSaturatedOverlap_transverse B₂ B₁ v = w ∧ a + clockSaturatedOverlap_phase B₂ B₁ v = 0
  exact ⟨Subtype.ext (congrArg (fun b : G × B₁.diskOpen => b.2.1) h),congrArg Prod.fst h⟩

/-- The actual transverse changes are mutual inverses on the whole
overlap, with its original true open-subtype carriers. -/
def clockSaturatedOverlap_transverseEquiv :
    clockSaturatedOverlapDisk B₁ B₂ ≃ clockSaturatedOverlapDisk B₂ B₁ :=
  ⟨clockSaturatedOverlap_transverse B₁ B₂,clockSaturatedOverlap_transverse B₂ B₁,
    fun w => (clockSaturatedOverlap_reverse B₁ B₂ w).1,
    fun w => (clockSaturatedOverlap_reverse B₂ B₁ w).1⟩

/-- Literal full phase and transverse coordinates on the actual overlap. -/
def clockSaturatedOverlap_coordinates (x : G × clockSaturatedOverlapDisk B₁ B₂) :
    G × clockSaturatedOverlapDisk B₂ B₁ :=
  (x.1 + clockSaturatedOverlap_phase B₁ B₂ x.2,clockSaturatedOverlap_transverse B₁ B₂ x.2)

private theorem clockSaturatedOverlap_coordinates_reverse (x : G × clockSaturatedOverlapDisk B₁ B₂) :
    clockSaturatedOverlap_coordinates B₂ B₁ (clockSaturatedOverlap_coordinates B₁ B₂ x) = x := by
  have h := clockSaturatedOverlap_reverse B₁ B₂ x.2
  apply Prod.ext
  · change (x.1 + clockSaturatedOverlap_phase B₁ B₂ x.2) +
        clockSaturatedOverlap_phase B₂ B₁ (clockSaturatedOverlap_transverse B₁ B₂ x.2) = x.1
    rw [add_assoc,h.2,add_zero]
  · exact h.1

/-- The two full overlap coordinate changes are exactly inverse. -/
def clockSaturatedOverlap_coordinatesEquiv :
    G × clockSaturatedOverlapDisk B₁ B₂ ≃ G × clockSaturatedOverlapDisk B₂ B₁ :=
  ⟨clockSaturatedOverlap_coordinates B₁ B₂,clockSaturatedOverlap_coordinates B₂ B₁,
    clockSaturatedOverlap_coordinates_reverse B₁ B₂,clockSaturatedOverlap_coordinates_reverse B₂ B₁⟩

#print axioms clockSaturatedOverlap_mem_iff
#print axioms clockSaturatedOverlap_range
#print axioms clockSaturatedOverlap_parameters_realize
#print axioms clockSaturatedOverlap_readout
#print axioms clockSaturatedOverlap_reverse
#print axioms clockSaturatedOverlap_transverseEquiv
#print axioms clockSaturatedOverlap_coordinatesEquiv
end CannasHarness.Chapter28CompactClockSaturatedOverlap

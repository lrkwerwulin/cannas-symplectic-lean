import CannasHarness.Chapter28ClockSaturatedOrbitQuotient
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28ClockOrbitQuotientChart
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient

variable {G W V N : Type*} [AddCommGroup G] [TopologicalSpace G] [TopologicalSpace N]
  [AddAction G N] [PseudoMetricSpace W] [Zero W] [PseudoMetricSpace V] [Zero V]
  {r s : N} {σ : W → N} {η : V → N} {ε ξ : ℝ}
  (B : CompactClockSaturatedProduct (G:=G) r σ ε)
  (C : CompactClockSaturatedProduct (G:=G) s η ξ)
  (hπ : IsOpenMap (clockOrbitProjection G : N → ClockOrbitQuotient G N))

private theorem clockOrbitChart_diskNonempty : Nonempty B.diskOpen :=
  ⟨⟨0,Metric.mem_ball_self B.radius_pos⟩⟩

private theorem clockOrbitChart_windowNonempty : Nonempty (clockOrbitWindow B hπ) :=
  ⟨clockOrbitDiskPoint B hπ ⟨0,Metric.mem_ball_self B.radius_pos⟩⟩

/-- This is a genuine open partial homeomorphism of the original
orbit quotient, obtained by descending the literal disk section. -/
def clockOrbitChart : OpenPartialHomeomorph (ClockOrbitQuotient G N) W :=
  let u := (clockOrbitWindow B hπ).openPartialHomeomorphSubtypeCoe
    (clockOrbitChart_windowNonempty B hπ)
  let d := B.diskOpen.openPartialHomeomorphSubtypeCoe (clockOrbitChart_diskNonempty B)
  u.symm.trans ((clockOrbitDiskHomeomorph B hπ).symm.transOpenPartialHomeomorph d)

theorem clockOrbitChart_source :
    (clockOrbitChart B hπ).source = (clockOrbitWindow B hπ : Set (ClockOrbitQuotient G N)) := by
  let U := clockOrbitWindow B hπ
  let u := U.openPartialHomeomorphSubtypeCoe (clockOrbitChart_windowNonempty B hπ)
  let d := B.diskOpen.openPartialHomeomorphSubtypeCoe (clockOrbitChart_diskNonempty B)
  let f := (clockOrbitDiskHomeomorph B hπ).symm
  have hz : (f.transOpenPartialHomeomorph d).source = univ := by
    change f ⁻¹' d.source = univ
    rw [show d.source=univ from rfl,preimage_univ]
  change (u.symm.trans (f.transOpenPartialHomeomorph d)).source = (U : Set (ClockOrbitQuotient G N))
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,hz,preimage_univ,inter_univ]
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

theorem clockOrbitChart_target :
    (clockOrbitChart B hπ).target = (B.diskOpen : Set W) := by
  let U := clockOrbitWindow B hπ
  let u := U.openPartialHomeomorphSubtypeCoe (clockOrbitChart_windowNonempty B hπ)
  let d := B.diskOpen.openPartialHomeomorphSubtypeCoe (clockOrbitChart_diskNonempty B)
  let f := (clockOrbitDiskHomeomorph B hπ).symm
  change (u.symm.trans (f.transOpenPartialHomeomorph d)).target = (B.diskOpen : Set W)
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,
    show u.source=univ from rfl,preimage_univ,inter_univ]
  change d.target = (B.diskOpen : Set W)
  exact TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target _ _

theorem clockOrbitChart_apply_section (w : B.diskOpen) :
    clockOrbitChart B hπ (clockOrbitProjection G (σ w.1)) = w.1 := by
  let U := clockOrbitWindow B hπ
  let u := U.openPartialHomeomorphSubtypeCoe (clockOrbitChart_windowNonempty B hπ)
  let f := clockOrbitDiskHomeomorph B hπ
  have hu : u.symm (f w : ClockOrbitQuotient G N) = f w :=
    u.left_inv (show f w ∈ u.source from mem_univ _)
  change (f.symm (u.symm (f w : ClockOrbitQuotient G N)) : W) = w.1
  exact congrArg Subtype.val ((congrArg f.symm hu).trans (f.symm_apply_apply w))

theorem clockOrbitChart_symm_apply (w : B.diskOpen) :
    (clockOrbitChart B hπ).symm w.1 = clockOrbitProjection G (σ w.1) := by
  have hx : clockOrbitProjection G (σ w.1) ∈ (clockOrbitChart B hπ).source :=
    (clockOrbitChart_source B hπ).symm ▸ (clockOrbitDiskPoint B hπ w).2
  exact (congrArg (clockOrbitChart B hπ).symm (clockOrbitChart_apply_section B hπ w)).symm.trans
    ((clockOrbitChart B hπ).left_inv hx)

theorem clockOrbitChart_apply_product (a : G) (w : B.diskOpen) :
    clockOrbitChart B hπ (clockOrbitProjection G (B.homeomorph (a,w) : N)) = w.1 :=
  (congrArg (clockOrbitChart B hπ) (clockOrbitProjection_product B hπ a w)).trans
    (clockOrbitChart_apply_section B hπ w)

/-- The quotient transition has exactly the full old transverse cut
as source, not a smaller set or a domain on a replacement quotient. -/
theorem clockOrbitChart_transition_source :
    ((clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)).source =
      (clockSaturatedOverlapDisk B C : Set W) := by
  let b := clockOrbitChart B hπ
  let c := clockOrbitChart C hπ
  change (b.symm.trans c).source = (clockSaturatedOverlapDisk B C : Set W)
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    show b.target = (B.diskOpen:Set W) from clockOrbitChart_target B hπ,
    show c.source = (clockOrbitWindow C hπ : Set (ClockOrbitQuotient G N)) from clockOrbitChart_source C hπ]
  ext x
  constructor
  · rintro ⟨hx,h⟩
    have he : b.symm x = clockOrbitProjection G (σ x) := clockOrbitChart_symm_apply B hπ ⟨x,hx⟩
    have hp : clockOrbitProjection G (σ x) ∈ clockOrbitWindow C hπ :=
      he ▸ (show b.symm x ∈ clockOrbitWindow C hπ from h)
    exact ⟨hx,(clockOrbitWindow_mem_iff C hπ (σ x)).mp hp⟩
  · rintro ⟨hx,h⟩
    have he : b.symm x = clockOrbitProjection G (σ x) := clockOrbitChart_symm_apply B hπ ⟨x,hx⟩
    have hp : b.symm x ∈ clockOrbitWindow C hπ :=
      he.symm ▸ (clockOrbitWindow_mem_iff C hπ (σ x)).mpr h
    exact ⟨hx,hp⟩

theorem clockOrbitChart_transition_target :
    ((clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)).target =
      (clockSaturatedOverlapDisk C B : Set V) := by
  have h := clockOrbitChart_transition_source C B hπ
  rw [←OpenPartialHomeomorph.symm_symm (clockOrbitChart B hπ), ←OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] at h
  exact h

/-- On the entire actual common quotient chart the phase has
disappeared, and the change is exactly the already verified native
transverse readout between the two original saturated windows. -/
theorem clockOrbitChart_transition_apply (w : clockSaturatedOverlapDisk B C) :
    ((clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)) w.1 =
      (clockSaturatedOverlap_transverse B C w : V) := by
  let v := clockSaturatedOverlap_transverse B C w
  let x := clockSaturatedOverlap_diskInclusion B C w
  let y := clockSaturatedOverlap_diskInclusion C B v
  let a := clockSaturatedOverlap_phase B C w
  have h : a +ᵥ η y.1 = σ w.1 := clockSaturatedOverlap_parameters_realize B C w
  have he : clockOrbitProjection G (σ w.1) = clockOrbitProjection G (η y.1) :=
    (congrArg (clockOrbitProjection G) h).symm.trans (clockOrbitProjection_vadd a (η y.1))
  change clockOrbitChart C hπ ((clockOrbitChart B hπ).symm x.1) = y.1
  exact (congrArg (clockOrbitChart C hπ) ((clockOrbitChart_symm_apply B hπ x).trans he)).trans
    (clockOrbitChart_apply_section C hπ y)

#print axioms clockOrbitChart_source
#print axioms clockOrbitChart_target
#print axioms clockOrbitChart_symm_apply
#print axioms clockOrbitChart_apply_product
#print axioms clockOrbitChart_transition_source
#print axioms clockOrbitChart_transition_target
#print axioms clockOrbitChart_transition_apply
end CannasHarness.Chapter28ClockOrbitQuotientChart

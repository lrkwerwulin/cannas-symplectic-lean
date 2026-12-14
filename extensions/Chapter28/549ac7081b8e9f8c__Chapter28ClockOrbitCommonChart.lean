import CannasHarness.Chapter28ClockOrbitQuotientChart
import CannasHarness.Chapter28NativeClockSaturatedOverlap
import CannasHarness.Chapter28ClockOrbitCommonModel

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ClockOrbitCommonChart
open CannasHarness.Chapter28CompactClockPhaseLocalProductTopology
open CannasHarness.Chapter28CompactClockSaturatedOverlap
open CannasHarness.Chapter28ClockSaturatedOrbitQuotient
open CannasHarness.Chapter28ClockOrbitQuotientChart

variable {G W V P N : Type*} [AddCommGroup G] [TopologicalSpace G]
  [TopologicalSpace N] [AddAction G N] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {r s : N} {σ : W → N} {η : V → N} {ε ξ : ℝ}
  (B : CompactClockSaturatedProduct (G:=G) r σ ε)
  (C : CompactClockSaturatedProduct (G:=G) s η ξ)
  (hπ : IsOpenMap (clockOrbitProjection G : N → ClockOrbitQuotient G N))

/-- Exact checked native overlap data on the two old, whole
transverse cuts. Its actual original witness is supplied separately
from the original two-center quotient transition result. -/
abbrev ClockOrbitNativeTransverseOverlap : Prop :=
  let U := clockSaturatedOverlapDisk B C
  let V' := clockSaturatedOverlapDisk C B
  letI : ChartedSpace W U := TopologicalSpace.Opens.instChartedSpace (H:=W) U
  letI : ChartedSpace V V' := TopologicalSpace.Opens.instChartedSpace (H:=V) V'
  ∃ k : Diffeomorph 𝓘(ℝ,W) 𝓘(ℝ,V) U V' ∞,
    k.toEquiv = clockSaturatedOverlap_transverseEquiv B C

/-- The actual old quotient transition, as an open partial map
between real models, is smooth on its entire true source. This is a
restriction of the existing native transverse diffeomorphism, not
a pre-existing chart on the quotient. -/
theorem clockOrbitChart_transition_contDiffOn (hK : ClockOrbitNativeTransverseOverlap B C) :
    let c := (clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)
    ContDiffOn ℝ ∞ c c.source := by
  let U := clockSaturatedOverlapDisk B C
  let V' := clockSaturatedOverlapDisk C B
  let IW := 𝓘(ℝ,W)
  let IV := 𝓘(ℝ,V)
  letI : ChartedSpace W U := TopologicalSpace.Opens.instChartedSpace (H:=W) U
  letI : ChartedSpace V V' := TopologicalSpace.Opens.instChartedSpace (H:=V) V'
  let c := (clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)
  obtain ⟨k,hk⟩ := hK
  have hp : ContMDiff IW IV ∞ (fun x : U => (k x : V)) :=
    (contMDiff_subtype_val (I:=IV) (U:=V')).comp k.contMDiff
  have hE (x : U) : c x.1 = (k x : V) :=
    (clockOrbitChart_transition_apply B C hπ x).trans
      (congrArg (fun f : U ≃ V' => (f x : V)) hk).symm
  have hC : ContMDiff IW IV ∞ (fun x : U => c x.1) := hp.congr hE
  change ContDiffOn ℝ ∞ c c.source
  intro x hx
  have hSource : c.source = (U : Set W) := clockOrbitChart_transition_source B C hπ
  have hxU : x ∈ (U : Set W) := hSource ▸ hx
  let u : U := ⟨x,hxU⟩
  have hAt : ContMDiffAt IW IV ∞ c x :=
    (contMDiffAt_subtype_iff (I:=IW) (I':=IV) (U:=U) (f:=(c:W → V)) (x:=u)).mp hC.contMDiffAt
  exact hAt.contDiffAt.contDiffWithinAt

/-- Keep the old quotient source and postcompose its literal
coordinates with the given actual continuous linear identification. -/
def clockOrbitCommonChart (J : W ≃L[ℝ] P) : OpenPartialHomeomorph (ClockOrbitQuotient G N) P :=
  (clockOrbitChart B hπ).transHomeomorph J.toHomeomorph

theorem clockOrbitCommonChart_source (J : W ≃L[ℝ] P) :
    (clockOrbitCommonChart B hπ J).source = (clockOrbitWindow B hπ : Set (ClockOrbitQuotient G N)) :=
  clockOrbitChart_source B hπ

theorem clockOrbitCommonChart_target (J : W ≃L[ℝ] P) :
    (clockOrbitCommonChart B hπ J).target = J.symm ⁻¹' (B.diskOpen : Set W) := by
  change J.symm ⁻¹' (clockOrbitChart B hπ).target = _
  rw [clockOrbitChart_target]

def clockOrbitCommonTransition (J : W ≃L[ℝ] P) (K : V ≃L[ℝ] P) : OpenPartialHomeomorph P P :=
  (clockOrbitCommonChart B hπ J).symm.trans (clockOrbitCommonChart C hπ K)

/-- The common-model transition domain is the exact transported
overlap cut of the two original charts. -/
theorem clockOrbitCommonTransition_source (J : W ≃L[ℝ] P) (K : V ≃L[ℝ] P) :
    (clockOrbitCommonTransition B C hπ J K).source = J.symm ⁻¹' (clockSaturatedOverlapDisk B C : Set W) := by
  let b := clockOrbitChart B hπ
  let c := clockOrbitChart C hπ
  change ((clockOrbitCommonChart B hπ J).symm.trans (clockOrbitCommonChart C hπ K)).source = _
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  change (J.symm ⁻¹' b.target) ∩ (J.symm ⁻¹' (b.symm ⁻¹' c.source)) =
    J.symm ⁻¹' (clockSaturatedOverlapDisk B C : Set W)
  rw [←clockOrbitChart_transition_source B C hπ,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,preimage_inter]

theorem clockOrbitCommonTransition_target (J : W ≃L[ℝ] P) (K : V ≃L[ℝ] P) :
    (clockOrbitCommonTransition B C hπ J K).target = K.symm ⁻¹' (clockSaturatedOverlapDisk C B : Set V) := by
  have h : (clockOrbitCommonTransition B C hπ J K).symm = clockOrbitCommonTransition C B hπ K J := by
    simp only [clockOrbitCommonTransition,OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  exact (congrArg (fun e : OpenPartialHomeomorph P P => e.source) h).trans
    (clockOrbitCommonTransition_source C B hπ K J)

/-- The value on that exact cut is the original transverse readout
with only the two verified linear model identifications added. -/
theorem clockOrbitCommonTransition_apply (J : W ≃L[ℝ] P) (K : V ≃L[ℝ] P)
    (w : clockSaturatedOverlapDisk B C) :
    clockOrbitCommonTransition B C hπ J K (J w.1) =
      K (clockSaturatedOverlap_transverse B C w : V) := by
  change K (clockOrbitChart C hπ ((clockOrbitChart B hπ).symm (J.symm (J w.1)))) = _
  rw [J.symm_apply_apply]
  exact congrArg K (clockOrbitChart_transition_apply B C hπ w)

theorem clockOrbitCommonTransition_contDiffOn (J : W ≃L[ℝ] P) (K : V ≃L[ℝ] P)
    (hK : ClockOrbitNativeTransverseOverlap B C) :
    ContDiffOn ℝ ∞ (clockOrbitCommonTransition B C hπ J K) (clockOrbitCommonTransition B C hπ J K).source := by
  let d := (clockOrbitChart B hπ).symm.trans (clockOrbitChart C hπ)
  let c := clockOrbitCommonTransition B C hπ J K
  have hd : ContDiffOn ℝ ∞ d d.source := clockOrbitChart_transition_contDiffOn B C hπ hK
  have hMaps : MapsTo J.symm c.source d.source := by
    intro w hw
    have hs : w ∈ J.symm ⁻¹' (clockSaturatedOverlapDisk B C : Set W) :=
      clockOrbitCommonTransition_source B C hπ J K ▸ hw
    have hx : J.symm w ∈ clockSaturatedOverlapDisk B C := hs
    exact (clockOrbitChart_transition_source B C hπ).symm ▸ hx
  have hJ : ContDiff ℝ ∞ J.symm := J.symm.contDiff
  have hL : ContDiff ℝ ∞ K := K.contDiff
  exact (hL.comp_contDiffOn (hd.comp hJ.contDiffOn hMaps)).congr (fun _ _ => rfl)

#print axioms clockOrbitChart_transition_contDiffOn
#print axioms clockOrbitCommonChart_source
#print axioms clockOrbitCommonChart_target
#print axioms clockOrbitCommonTransition_source
#print axioms clockOrbitCommonTransition_target
#print axioms clockOrbitCommonTransition_apply
#print axioms clockOrbitCommonTransition_contDiffOn
end CannasHarness.Chapter28ClockOrbitCommonChart

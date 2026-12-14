import CannasHarness.Chapter30ActualNativeFiniteAnchoredPhaseCover
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ActualRankTwoFiniteAnchoredBandCoverAudit

private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private theorem quarter_mem : |(1/4:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) half_mem (1:Fin 2)
private abbrev b := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/4) quarter_mem (1:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

private theorem clocks_distinct : b ≠ t := by
  intro h
  have he := congrArg (fun s : C => s.val (0:Fin 2)) h
  change b.val (0:Fin 2) = t.val (0:Fin 2) at he
  have hb : b.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have ht : t.val (0:Fin 2) = 0 := book_actual_marked_axis_clock_off _ _ (by decide)
  rw [hb,ht] at he
  norm_num at he

variable {G E F H M V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [MulAction G M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x) = μ x}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv 0)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "La" => (BookPhysicalMomentFibre μ hInv (0+a.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "ea" => (bookActualBandLayerHomeo P a)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local instance actualRankTwoFiniteCoverReferenceProduct :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

variable (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
  (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=BookPhysicalMomentFibre μ hInv 0))
  (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
  {α : Fin 2 → BookPhysicalMomentFibre μ hInv 0 → F →L[ℝ] ℝ}
  {κ : Fin 2 → BookNativeTwoForm F (BookPhysicalMomentFibre μ hInv 0)}
  (K : BookActualSignedCouplingEval P Ω
    (bookNativeTwoPullback (E:=F) (F:=E) (Subtype.val : BookPhysicalMomentFibre μ hInv 0 → M) Ω) α κ)
  (hMul : ContMDiff ((𝓘(ℝ,V)).prod 𝓘(ℝ,V)) 𝓘(ℝ,V) ∞ (fun z : G×G => z.1*z.2))
  (hProper : IsProperMap μ)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

/-- An arbitrary point of the literal physical band has
actual coordinates in one member of the finite chosen family,
with its original orbit class and moment recovered exactly. -/
theorem audit_actual_finite_phase_cover_reconstructs_arbitrary_original_point (u : U) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    ∃ (j : ↥A.centers) (hu : u∈bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt j.val) D.smoothMoment.continuous),
      let S := B.sectionAt j.val
      let J := A.chart j
      let v : bookActualAnchoredPhasePhysicalOpen P a S D.smoothMoment.continuous := ⟨u,hu⟩
      let w := J.physical.symm v
      (J.physical w).val = u ∧
        J.orbit (bookActualAnchoredPhaseProjection P a S D.smoothMoment.continuous v) = (w.1.2,w.2) ∧
        μ u.val = 0+w.2.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  obtain ⟨j,hj⟩ := A.coversPhysical u
  let S := B.sectionAt j.val
  let J := A.chart j
  let W := bookActualAnchoredPhasePhysicalOpen P a S D.smoothMoment.continuous
  let v : W := ⟨u,hj⟩
  let w := J.physical.symm v
  have hv : J.physical w = v := J.physical.apply_symm_apply v
  refine ⟨j,hj,congrArg (fun u' : W => u'.val) hv,?_,?_⟩
  · exact (congrArg (fun u' : W =>
      J.orbit (bookActualAnchoredPhaseProjection P a S D.smoothMoment.continuous u')) hv).symm.trans
        (J.classExact w)
  · exact (congrArg (fun u' : W => μ u'.val.val) hv).symm.trans (J.momentExact w)

/-- A single finite index works on a genuine translated orbit
at two different marked clocks. The native chart retains one
and the same anchor base and the two distinct original classes. -/
theorem audit_actual_finite_same_anchor_one_chart_two_marked_clocks (z : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let u : U₀ := P.physical ((1:G) • z,b)
    let v : U₀ := P.physical (g • z,t)
    ∃ j : ↥A.centers,
      let S := B.sectionAt j.val
      let J := A.chart j
      let W := bookActualAnchoredPhasePhysicalOpen P a S D.smoothMoment.continuous
      let O := bookActualAnchoredPhaseBase P a S
      ∃ (hu : (u : U)∈W) (hv : (v : U)∈W),
        let qu : O := ⟨p_U u,hu⟩
        let qv : O := ⟨p_U v,hv⟩
        (J.orbit qu).1 = (J.orbit qv).1 ∧
          (J.orbit qu).2 = b ∧ (J.orbit qv).2 = t ∧ p_U u ≠ p_U v := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  obtain ⟨j,hj⟩ := A.coversWholeReferenceOrbit z
  let S := B.sectionAt j.val
  let J := A.chart j
  let O := bookActualAnchoredPhaseBase P a S
  let u := P.physical ((1:G) • z,b)
  let v := P.physical (g • z,t)
  have hu := (hj 1 b).1
  have hv := (hj g t).1
  let qu : O := ⟨p_U u,hu⟩
  let qv : O := ⟨p_U v,hv⟩
  have hR (g' : G) (s : C) : ρa (p_U (P.physical (g' • z,s))) = (pa (ea z),s) := by
    rw [book_actual_anchored_band_readout_class]
    change (pa (ea (P.physical.symm (P.physical (g' • z,s))).1),
      (P.physical.symm (P.physical (g' • z,s))).2) = (pa (ea z),s)
    rw [P.physical.symm_apply_apply,book_actual_band_layer_homeo_equivariant,book_actual_fixed_orbit_class_smul]
  have hs := (J.baseExact qu).trans (hR 1 b)
  have ht := (J.baseExact qv).trans (hR g t)
  have hS : (J.orbit qu).2 = b := congrArg (Prod.snd : Qa×C → C) hs
  have hT : (J.orbit qv).2 = t := congrArg (Prod.snd : Qa×C → C) ht
  refine ⟨j,hu,hv,Subtype.ext ((congrArg (Prod.fst : Qa×C→Qa) hs).trans
    (congrArg (Prod.fst : Qa×C→Qa) ht).symm),hS,hT,?_⟩
  intro he
  have hq : qu = qv := Subtype.ext he
  exact clocks_distinct (hS.symm.trans
    ((congrArg (fun q : O => (J.orbit q).2) hq).trans hT))

end ActualRankTwoFiniteAnchoredBandCoverAudit

#print axioms book_actual_anchored_phase_physical_image
#print axioms book_actual_anchored_phase_layer_physical_mem
#print axioms book_actual_anchored_phase_layer_orbit_mem
#print axioms book_actual_proper_same_anchor_finite_band_saturation
#print axioms BookActualNativeAnchoredPhasePatch
#print axioms BookActualNativeFiniteAnchoredPhaseCover
#print axioms bookActualNativeProperFiniteAnchoredPhaseCover
#print axioms ActualRankTwoFiniteAnchoredBandCoverAudit.audit_actual_finite_phase_cover_reconstructs_arbitrary_original_point
#print axioms ActualRankTwoFiniteAnchoredBandCoverAudit.audit_actual_finite_same_anchor_one_chart_two_marked_clocks

end Cannas.ActualBookNearbyFree

import CannasHarness.Chapter30ActualNativeAnchoredBandPhaseChart
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoAnchoredBandPhaseAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem neg_half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private abbrev anchor := bookActualMarkedAxisClock (-1/2) neg_half_mem (1:Fin 2)
private abbrev other := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)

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
local notation "C" => (bookActualClockOpens Y 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "La" => (BookPhysicalMomentFibre μ hInv (0+anchor.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+anchor.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "p_U" => (bookBandOrbitClass G : U₀ → BookBandOrbitQuotient G U₀)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "IE" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IP" => (ModelWithCorners.prod IV IH)
local notation "IPH" => (ModelWithCorners.prod IP IY)
local instance bookActualRankTwoAnchoredPhaseProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- At the exact negative rank-two anchor, translate the actual
chosen original section center by a nonidentity element. The
band chart returns the same translated physical point, with the
same fixed class and genuinely distinct phase coordinates. -/
theorem audit_actual_rank_two_band_phase_nonidentity_at_anchor
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (x : La)
    (g : G) (hg : g ≠ 1) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedLevelAtlas (F:=F) anchor P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
    let B := bookActualTransportedNativePrincipalAtlas P anchor m Ω A₀ D K hMul
    let S := B.sectionAt x
    let q : S.base := ⟨pa x,S.memCenter⟩
    let W := bookActualAnchoredPhasePhysicalOpen P anchor S D.smoothMoment.continuous
    ∃ J : Diffeomorph IPH IE ((G×S.base)×C) W ∞,
      (J (((1:G),q),anchor)).val = bookActualBandLayerIncl anchor x ∧
      (J ((g,q),anchor)).val = bookActualBandLayerIncl anchor (g • x) ∧
      (J ((g,q),anchor)).val ≠ (J (((1:G),q),anchor)).val ∧
      p_U (J ((g,q),anchor)).val = p_U (J (((1:G),q),anchor)).val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedLevelAtlas (F:=F) anchor P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
  let B := bookActualTransportedNativePrincipalAtlas P anchor m Ω A₀ D K hMul
  let S := B.sectionAt x
  let q : S.base := ⟨pa x,S.memCenter⟩
  obtain ⟨J,_,_,_,_,_,_,_,hAnchor,_⟩ :=
    book_actual_native_anchored_band_phase_chart P anchor D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst x B
  have hx : S.lift q = x := S.center
  have h1 : (J (((1:G),q),anchor)).val = bookActualBandLayerIncl anchor x := by
    exact (hAnchor (1,q)).trans (congrArg (bookActualBandLayerIncl anchor) ((one_smul G _).trans hx))
  have h2 : (J ((g,q),anchor)).val = bookActualBandLayerIncl anchor (g • x) :=
    (hAnchor (g,q)).trans (congrArg (bookActualBandLayerIncl anchor) (congrArg (g • ·) hx))
  refine ⟨J,h1,h2,?_,?_⟩
  · intro h
    have hEq : ((g,q),anchor) = (((1:G),q),anchor) := J.injective (Subtype.ext h)
    exact hg (congrArg (fun w : (G×S.base)×C => w.1.1) hEq)
  · rw [h2,h1,← book_actual_native_joint_orbit_layer_class P anchor (g • x),
      ← book_actual_native_joint_orbit_layer_class P anchor x,
      book_actual_fixed_orbit_class_smul]

/-- At a different, genuine positive clock axis, the unit-phase
section is literally the existing #655 joint family at the
same quotient base point and hits the ordered original level. -/
theorem audit_actual_rank_two_band_phase_unit_at_other_clock
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (x : La) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := bookActualTransportedLevelAtlas (F:=F) anchor P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
    let B := bookActualTransportedNativePrincipalAtlas P anchor m Ω A₀ D K hMul
    let S := B.sectionAt x
    let W := bookActualAnchoredPhasePhysicalOpen P anchor S D.smoothMoment.continuous
    let Uq := bookActualAnchoredPhaseBase P anchor S
    ∃ (J : Diffeomorph IPH IE ((G×S.base)×C) W ∞) (Qd : Diffeomorph IQ IHC Uq (S.base×C) ∞),
      ∀ q : S.base,
        let w := J (((1:G),q),other)
        w.val = bookActualNativeJointBandSection P (bookActualAnchoredPhaseReferenceBase P anchor S)
          (bookActualAnchoredPhaseReferenceSection P anchor S) (Qd.symm (q,other)) ∧
        μ w.val.val = 0+other.val ∧
        Qd (bookActualAnchoredPhaseProjection P anchor S D.smoothMoment.continuous w) = (q,other) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := bookActualTransportedLevelAtlas (F:=F) anchor P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) anchor P
  let B := bookActualTransportedNativePrincipalAtlas P anchor m Ω A₀ D K hMul
  obtain ⟨J,Qd,_,_,hBase,_,hClock,_,_,hSection⟩ :=
    book_actual_native_anchored_band_phase_chart P anchor D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst x B
  exact ⟨J,Qd,fun q => ⟨hSection q other,hClock ((1,q),other),hBase ((1,q),other)⟩⟩

end ActualRankTwoAnchoredBandPhaseAudit

#print axioms bookNativeOpenProductReadoutRestriction
#print axioms book_native_open_product_readout_restriction_exact
#print axioms bookActualAnchoredPhysicalBandReadoutHomeo
#print axioms book_actual_anchored_physical_band_readout_anchor
#print axioms bookActualAnchoredOrbitBandReadoutHomeo
#print axioms book_actual_anchored_band_readout_class
#print axioms book_actual_anchored_orbit_band_readout_anchor
#print axioms bookActualNativeAnchoredPhysicalBandReadout
#print axioms book_actual_native_anchored_physical_band_same_homeo
#print axioms bookActualNativeAnchoredOrbitBandReadout
#print axioms book_actual_native_anchored_orbit_band_same_homeo
#print axioms book_actual_anchored_band_write_equivariant
#print axioms bookActualAnchoredPhaseReferenceBase
#print axioms bookActualAnchoredPhaseBase
#print axioms book_actual_anchored_phase_base_iff
#print axioms bookActualAnchoredPhasePhysicalOpen
#print axioms book_actual_anchored_phase_physical_open_iff
#print axioms bookActualAnchoredPhaseFixedPoint
#print axioms bookActualAnchoredPhaseProjection
#print axioms bookActualAnchoredPhaseReferenceSection
#print axioms book_actual_native_anchored_band_phase_chart
#print axioms ActualRankTwoAnchoredBandPhaseAudit.audit_actual_rank_two_band_phase_nonidentity_at_anchor
#print axioms ActualRankTwoAnchoredBandPhaseAudit.audit_actual_rank_two_band_phase_unit_at_other_clock

end Cannas.ActualBookNearbyFree

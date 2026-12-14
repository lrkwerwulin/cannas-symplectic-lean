import CannasHarness.Chapter30ActualNativeAnchoredBandOverlap
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ActualRankTwoAnchoredBandOverlapAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem neg_half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private theorem quarter_mem : |(1/4:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) neg_half_mem (1:Fin 2)
private abbrev b := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/4) quarter_mem (1:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

private theorem anchors_distinct : a ≠ b := by
  intro h
  have hx := congrArg (fun z : C => z.val (1:Fin 2)) h
  change a.val (1:Fin 2) = b.val (1:Fin 2) at hx
  have ha : a.val (1:Fin 2) = (-1/2:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hb : b.val (1:Fin 2) = 0 := book_actual_marked_axis_clock_off _ _ (by decide)
  rw [ha,hb] at hx
  norm_num at hx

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
local notation "Lb" => (BookPhysicalMomentFibre μ hInv (0+b.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+a.val))
local notation "Qb" => (BookPhysicalMomentQuotient μ hInv (0+b.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "p_U" => (bookBandOrbitClass G : U₀ → BookBandOrbitQuotient G U₀)
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "pb" => (bookBandOrbitClass G : Lb → Qb)
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "IE" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IHC" => (ModelWithCorners.prod IH IY)
local notation "IP" => (ModelWithCorners.prod IV IH)
local notation "IPH" => (ModelWithCorners.prod IP IY)
local instance rankTwoAnchoredPhaseOverlapProductChart :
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

/-- A translated true target anchor center forces the actual
gauge to be g⁻¹, not a chosen identity label, at a real common
class of the original two different fixed levels. -/
theorem audit_actual_two_anchor_translate_gauge (x : La) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedLevelAtlas (F:=F) b P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
    let A := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let B := bookActualTransportedNativePrincipalAtlas P b m Ω A₀ D K hMul
    let y : Lb := g • bookActualPhaseAnchorPhysicalChange P a b x
    let S := A.sectionAt x
    let T := B.sectionAt y
    ∃ q : bookActualPhaseAnchorOverlapBase P a b S T,
      q.val = pa x ∧ (bookActualPhaseAnchorOverlapBaseMap P a b S T q).val = pb y ∧
      bookActualPhaseAnchorOverlapGauge P a b S T B.free q = g⁻¹ := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedLevelAtlas (F:=F) b P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
  let A := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let B := bookActualTransportedNativePrincipalAtlas P b m Ω A₀ D K hMul
  let z := bookActualPhaseAnchorPhysicalChange P a b x
  let y : Lb := g • z
  let S := A.sectionAt x
  let T := B.sectionAt y
  have hbase : bookActualPhaseAnchorOrbitChange P a b (pa x) = pb y :=
    (book_actual_phase_anchor_change_class P a b x).trans
      (book_actual_fixed_orbit_class_smul G g z).symm
  have hOpen : bookActualPhaseAnchorOrbitChange P a b (pa x) ∈ T.base := by
    rw [hbase]
    exact T.memCenter
  let q : bookActualPhaseAnchorOverlapBase P a b S T :=
    ⟨pa x,⟨S.memCenter,hOpen⟩⟩
  let v := bookActualPhaseAnchorOverlapBaseMap P a b S T q
  let τ := bookActualPhaseAnchorOverlapGauge P a b S T B.free q
  refine ⟨q,rfl,hbase,?_⟩
  have hS : S.lift (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P a b S T) q) = x :=
    S.center
  have hT : T.lift (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P b a T S) v) = y := by
    have hv : Opens.inclusion (book_actual_phase_anchor_overlap_base_le P b a T S) v =
        (⟨pb y,T.memCenter⟩ : T.base) := Subtype.ext hbase
    exact (congrArg T.lift hv).trans T.center
  have hτ := book_actual_phase_anchor_overlap_gauge_spec P a b S T B.free q
  rw [hS,hT] at hτ
  have hfix : (τ*g) • z = z := by
    rw [mul_smul]
    exact hτ
  calc
    τ = (τ*g)*g⁻¹ := by rw [mul_assoc,mul_inv_cancel,mul_one]
    _ = g⁻¹ := by rw [B.free _ _ hfix,one_mul]

/-- At a third actual rank-two clock, the same nonunit gauge
computes the original physical overlap, its native inverse, and
the exact quotient readout of the same original point. -/
theorem audit_actual_two_anchor_native_at_third_clock (x : La) (g : G) (hg : g ≠ 1) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedLevelAtlas (F:=F) b P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let B := bookActualTransportedNativePrincipalAtlas P b m Ω A₀ D K hMul
    let y : Lb := g • bookActualPhaseAnchorPhysicalChange P a b x
    let S := A.sectionAt x
    let T := B.sectionAt y
    let Ua := bookActualPhaseAnchorOverlapBase P a b S T
    let Ub := bookActualPhaseAnchorOverlapBase P b a T S
    let O := bookActualPhaseAnchorOverlapOrbit P a b S T
    let W := bookActualPhaseAnchorOverlapPhysical P a b S T D.smoothMoment.continuous
    let pW : W → O := fun u => ⟨p_U u.val,u.property⟩
    let WS := bookActualAnchoredPhasePhysicalOpen P a S D.smoothMoment.continuous
    a ≠ b ∧ ∃ (q : Ua) (Ja : Diffeomorph IPH IE ((G×Ua)×C) W ∞)
      (Jb : Diffeomorph IPH IE ((G×Ub)×C) W ∞) (Db : Diffeomorph IQ IHC O (Ub×C) ∞)
      (Jold : Diffeomorph IPH IE ((G×S.base)×C) WS ∞),
      let qt := bookActualPhaseAnchorOverlapBaseMap P a b S T q
      let w := (((1:G),q),t)
      let w' := ((g⁻¹,qt),t)
      g⁻¹ ≠ 1 ∧ Jb.symm (Ja w) = w' ∧ Ja.symm (Jb w') = w ∧
        (Ja w).val = (Jb w').val ∧ μ (Ja w).val.val = 0+t.val ∧
        (Ja w).val = (Jold (((1:G),Opens.inclusion
          (book_actual_phase_anchor_overlap_base_le P a b S T) q),t)).val ∧
        ((Db (pW (Ja w))).1.val,(Db (pW (Ja w))).2) = (pb y,t) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedLevelAtlas (F:=F) b P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) b P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let B := bookActualTransportedNativePrincipalAtlas P b m Ω A₀ D K hMul
  let y : Lb := g • bookActualPhaseAnchorPhysicalChange P a b x
  let S := A.sectionAt x
  let T := B.sectionAt y
  let Ua := bookActualPhaseAnchorOverlapBase P a b S T
  let Ub := bookActualPhaseAnchorOverlapBase P b a T S
  let O := bookActualPhaseAnchorOverlapOrbit P a b S T
  let W := bookActualPhaseAnchorOverlapPhysical P a b S T D.smoothMoment.continuous
  let pW : W → O := fun u => ⟨p_U u.val,u.property⟩
  obtain ⟨q,_,hq,hτ⟩ := audit_actual_two_anchor_translate_gauge P m Ω A₀ D K hMul x g
  obtain ⟨Jold,_,hOld,_,_,_,_,_,_,_⟩ :=
    book_actual_native_anchored_band_phase_chart P a D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst x A
  obtain ⟨Ja,Jb,_,Db,hψ,_,_,_,hRep,hQ,hWrite,_,_,_,_⟩ :=
    book_actual_native_two_anchored_band_phase_overlap P a b D.smoothMoment K.smoothPhysical
      D.smoothInverseFirst x y A B
  let qt := bookActualPhaseAnchorOverlapBaseMap P a b S T q
  let w : (G×Ua)×C := (((1:G),q),t)
  let w' : (G×Ub)×C := ((g⁻¹,qt),t)
  have hfwd : Jb.symm (Ja w) = w' := by
    have h := hψ w
    change Jb.symm (Ja w) = ((1*bookActualPhaseAnchorOverlapGauge P a b S T B.free q,qt),t) at h
    rw [one_mul,hτ] at h
    exact h
  have hsame : Ja w = Jb w' := (hRep w).1.symm.trans (congrArg Jb hfwd)
  refine ⟨anchors_distinct,q,Ja,Jb,Db,Jold,fun h => hg (inv_eq_one.mp h),hfwd,?_,?_,(hRep w).2,?_,?_⟩
  · exact (congrArg (fun z : W => Ja.symm z) hsame.symm).trans (Ja.symm_apply_apply w)
  · exact congrArg (fun z : W => z.val) hsame
  · exact (hWrite w).trans (hOld (((1:G),Opens.inclusion
      (book_actual_phase_anchor_overlap_base_le P a b S T) q),t)).symm
  · have h : Db (pW (Ja w)) = (qt,t) := (hQ w).2
    exact Prod.ext ((congrArg (fun u : Ub×C => u.1.val) h).trans hq) (congrArg (Prod.snd : Ub×C → C) h)

end ActualRankTwoAnchoredBandOverlapAudit

#print axioms bookActualPhaseAnchorPhysicalChange
#print axioms bookActualPhaseAnchorOrbitChange
#print axioms book_actual_phase_anchor_reverse
#print axioms book_actual_phase_anchor_change_class
#print axioms book_actual_phase_anchor_change_equivariant
#print axioms book_actual_phase_anchor_write_same
#print axioms book_actual_phase_anchor_readout_orbit
#print axioms bookActualPhaseAnchorOverlapBase
#print axioms bookActualPhaseAnchorOverlapOrbit
#print axioms book_actual_phase_anchor_overlap_base_le
#print axioms book_actual_phase_anchor_overlap_orbit_iff
#print axioms book_actual_phase_anchor_overlap_orbit_swap
#print axioms bookActualPhaseAnchorOverlapBaseMap
#print axioms book_actual_phase_anchor_base_map_reverse
#print axioms bookActualPhaseAnchorOverlapPhysical
#print axioms book_actual_phase_anchor_overlap_physical_exact
#print axioms book_actual_phase_anchor_overlap_physical_iff
#print axioms book_actual_phase_anchor_overlap_physical_swap
#print axioms bookActualPhaseAnchorGaugePoint
#print axioms book_actual_phase_anchor_gauge_base
#print axioms bookActualPhaseAnchorOverlapGauge
#print axioms book_actual_phase_anchor_overlap_gauge_spec
#print axioms book_actual_phase_anchor_same_write
#print axioms book_actual_native_anchored_phase_restriction
#print axioms book_actual_native_two_anchored_band_phase_overlap
#print axioms ActualRankTwoAnchoredBandOverlapAudit.audit_actual_two_anchor_translate_gauge
#print axioms ActualRankTwoAnchoredBandOverlapAudit.audit_actual_two_anchor_native_at_third_clock

end Cannas.ActualBookNearbyFree

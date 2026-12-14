import CannasHarness.Chapter30ActualBandLiteralStockOverlapTranslations
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2450000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace ActualRankTwoLiteralPrincipalActionAudit

private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private theorem quarter_mem : |(1/4:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) half_mem (1:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
private abbrev s := bookActualMarkedAxisClock (1/4) quarter_mem (1:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

private theorem clocks_distinct : t ≠ s := by
  intro h
  have he := congrArg (fun x : C => x.val (0:Fin 2)) h
  change t.val (0:Fin 2) = s.val (0:Fin 2) at he
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hs : s.val (0:Fin 2) = 0 := book_actual_marked_axis_clock_off _ _ (by decide)
  rw [ht,hs] at he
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
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local instance actualRankTwoPrincipalActionReferenceProduct :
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
local notation "Fbr" =>
  (BookActualBandLiteralFibre (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "T" =>
  (BookActualBandFibreTagTotal (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "τT" =>
  (bookActualBandFibreTagTopology (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "aD" =>
  (bookActualBandLiteralFibreAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "aT" =>
  (bookActualBandFibreTagAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

/-- The actual literal fiber has an explicit unique original
translation, read by one genuinely selected finite stock chart. -/
theorem audit_actual_literal_principal_unique_phase (q : Q_U) (u v : Fbr q) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := τT
    letI := aT
    letI := aD q
    Continuous (fun w : G×T => w.1 • w.2) ∧
      ∃ (j : ↥A.centers) (hj : q∈(A.stockAt j).baseSet),
        let f := A.literalFibreChart j q hj
        let w : T := Bundle.TotalSpace.mk q u
        let e := A.taggedStockAt j
        ((f v)*(f u)⁻¹) • u = v ∧ (∃! g : G, g • u = v) ∧
          ∀ g : G, (g • w).proj = q ∧ e (g • w) = (q,g*(e w).2) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := τT
  letI := aT
  letI := aD q
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.2.1 q
  let f := A.literalFibreChart j q hj
  let w : T := Bundle.TotalSpace.mk q u
  let e := A.taggedStockAt j
  have hw : w∈e.source := e.mem_source.mpr hj
  have hFiber : ((f v)*(f u)⁻¹) • u = v := by
    apply f.injective
    change f (((f v)*(f u)⁻¹) • u) = f v
    rw [A.literal_stock_fibre_chart_left j q hj,mul_assoc,inv_mul_cancel,mul_one]
  exact ⟨book_actual_band_tag_action_continuous D.smoothMoment.continuous D.smoothAction.continuous,
    j,hj,hFiber,A.literal_stock_fibre_unique_translate q u v,fun g =>
      ⟨rfl,(A.tagged_stock_original_left j g w hw).2⟩⟩

/-- Two actual distinct marked clocks in the whole genuine
same-anchor stock overlap give the same fixed right multiplier.
If that known old multiplier is nonunit, the new transitions
are nonidentity there as well. -/
theorem audit_actual_tagged_stock_overlap_two_marked_clocks (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := τT
    ∀ (i j : ↥A.centers) (v : (B.sectionAt i.val).overlapBase (B.sectionAt j.val)),
      let qt := A.literalStockOverlapLift i j v t
      let qs := A.literalStockOverlapLift i j v s
      let d := (B.sectionAt i.val).overlapGauge (B.sectionAt j.val) B.free v
      let ei := A.taggedStockAt i
      let ej := A.taggedStockAt j
      qt.val ≠ qs.val ∧ ei.coordChange ej qt.val g = g*d ∧ ei.coordChange ej qs.val g = g*d ∧
        ej.coordChange ei qt.val (g*d) = g ∧
        (d ≠ 1 → ei.coordChange ej qt.val g ≠ g) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := τT
  dsimp only
  intro i j v
  let qt := A.literalStockOverlapLift i j v t
  let qs := A.literalStockOverlapLift i j v s
  let d := (B.sectionAt i.val).overlapGauge (B.sectionAt j.val) B.free v
  let ei := A.taggedStockAt i
  let ej := A.taggedStockAt j
  have ht : ((ρa) qt.val).2 = t :=
    congrArg (Prod.snd : Qa×C → C) ((ρa).apply_symm_apply (v.val,t))
  have hs : ((ρa) qs.val).2 = s :=
    congrArg (Prod.snd : Qa×C → C) ((ρa).apply_symm_apply (v.val,s))
  have heT : ei.coordChange ej qt.val g = g*d :=
    (A.tagged_stock_overlap_coord_change i j qt g).trans
      (congrArg (g * ·) (A.literal_stock_overlap_gauge_at_clock i j v t))
  have heS : ei.coordChange ej qs.val g = g*d :=
    (A.tagged_stock_overlap_coord_change i j qs g).trans
      (congrArg (g * ·) (A.literal_stock_overlap_gauge_at_clock i j v s))
  have hi : qt.val∈ei.baseSet := qt.property.1
  have hj : qt.val∈ej.baseSet := qt.property.2
  refine ⟨?_,heT,heS,?_,?_⟩
  · intro h
    exact clocks_distinct (ht.symm.trans ((congrArg (fun q : Q_U => ((ρa) q).2) h).trans hs))
  · exact (congrArg (ej.coordChange ei qt.val) heT.symm).trans
      ((ei.coordChange_coordChange ej ei hi hj g).trans (ei.coordChange_same_apply hi g))
  · intro hd h
    exact hd (mul_left_cancel (heT.symm.trans (h.trans (mul_one g).symm)))

end ActualRankTwoLiteralPrincipalActionAudit

#print axioms bookActualBandOriginalSmul
#print axioms book_actual_band_original_smul_class
#print axioms bookActualBandLiteralFibreAction
#print axioms bookActualBandFibreTagAction
#print axioms book_actual_band_literal_fibre_action_value
#print axioms book_actual_band_tag_action_exact
#print axioms book_actual_band_tag_action_fibre_mk
#print axioms book_actual_band_literal_fibre_action_transitive
#print axioms book_actual_band_original_smul_continuous
#print axioms book_actual_band_tag_action_continuous
#print axioms book_actual_band_literal_fibre_action_continuous
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_original_left
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_original_action_free
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_fibre_action_free
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_fibre_unique_translate
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_fibre_chart_left
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalStockJointOverlap
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalStockOverlapAnchor
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalStockOverlapGauge
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_overlap_gauge_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalStockOverlapLift
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_overlap_gauge_at_clock
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_overlap_inverse_same_rep
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_overlap_coord_change
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_overlap_reverse_multiplier
#print axioms ActualRankTwoLiteralPrincipalActionAudit.audit_actual_literal_principal_unique_phase
#print axioms ActualRankTwoLiteralPrincipalActionAudit.audit_actual_tagged_stock_overlap_two_marked_clocks

end Cannas.ActualBookNearbyFree

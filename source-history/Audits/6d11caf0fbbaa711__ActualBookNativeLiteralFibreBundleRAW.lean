import CannasHarness.Chapter30ActualBandLiteralStockFibreTopology
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2480000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle ContDiff Manifold

namespace ActualRankTwoLiteralFibreBundleAudit

private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private abbrev a := bookActualMarkedAxisClock (-1/2) half_mem (1:Fin 2)
private abbrev t := bookActualMarkedAxisClock (1/3) third_mem (0:Fin 2)
local notation "C" => (bookActualClockOpens Y 1)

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
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local instance actualRankTwoLiteralFibreReferenceProduct :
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
local notation "Fbr" =>
  (BookActualBandLiteralFibre (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "T" =>
  (BookActualBandFibreTagTotal (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "τT" =>
  (bookActualBandFibreTagTopology (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "H₁" =>
  (bookActualBandFibreTagHomeo (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

/-- One actual original physical point, tagged by its existing
orbit class, is in the selected stock FiberBundle chart.
The stock inverse returns the same point and these are the
actual finite chart pieces detecting the physical topology. -/
theorem audit_actual_tagged_stock_recovers_original_point (u : U) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := τT
    letI := A.literalStockFiberBundle
    let w := (H₁).symm u
    let e := FiberBundle.trivializationAt G Fbr (p_U u)
    w∈e.source ∧ (e w).1 = p_U u ∧ (H₁) (e.toOpenPartialHomeomorph.symm (e w)) = u ∧
      ∃ j : ↥A.centers, e = A.taggedStockAt j ∧
        ∀ k : ↥A.centers,
          IsOpen ((A.taggedStockAt k : T → Q_U×G) ''
            ((A.taggedStockAt k).source ∩ (H₁) ⁻¹' (A.stockAt j).source)) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := τT
  letI := A.literalStockFiberBundle
  let e := FiberBundle.trivializationAt G Fbr (p_U u)
  let w := (H₁).symm u
  have hBase : p_U u∈e.baseSet := FiberBundle.mem_baseSet_trivializationAt G Fbr (p_U u)
  have hw : w∈e.source := e.mem_source.mpr hBase
  have hAtlas : e∈FiberBundle.trivializationAtlas G Fbr :=
    FiberBundle.trivialization_mem_atlas G Fbr (p_U u)
  rw [A.literal_stock_bundle_atlas_exact] at hAtlas
  obtain ⟨j,hj⟩ := hAtlas
  refine ⟨hw,e.coe_fst hw,(congrArg (H₁) (e.toOpenPartialHomeomorph.left_inv hw)).trans
    ((H₁).apply_symm_apply u),j,hj.symm,?_⟩
  exact (A.tagged_stock_atlas_recovers_old_topology (A.stockAt j).source).mp (A.stockAt j).open_source

/-- At another actual rank-two clock, the stock FiberBundle
inverse and the homeomorphism from the real inherited fiber
return the same original physical representative and moment. -/
theorem audit_actual_tagged_stock_literal_fibre_marked_inverse (z : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := τT
    letI := A.literalStockFiberBundle
    let q := p_U (P.physical (z,t))
    let e := FiberBundle.trivializationAt G Fbr q
    let w := e.toOpenPartialHomeomorph.symm (q,g)
    ∃ (j : ↥A.centers) (hj : q∈(A.stockAt j).baseSet),
      e = A.taggedStockAt j ∧ w.proj = q ∧ p_U ((H₁) w) = q ∧
        ((A.literalFibreChart j q hj).symm g).val = (H₁) w ∧
        μ ((H₁) w).val = 0+t.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := τT
  letI := A.literalStockFiberBundle
  let q := p_U (P.physical (z,t))
  let e := FiberBundle.trivializationAt G Fbr q
  let w := e.toOpenPartialHomeomorph.symm (q,g)
  have hBase : q∈e.baseSet := FiberBundle.mem_baseSet_trivializationAt G Fbr q
  have hAtlas : e∈FiberBundle.trivializationAtlas G Fbr :=
    FiberBundle.trivialization_mem_atlas G Fbr q
  rw [A.literal_stock_bundle_atlas_exact] at hAtlas
  obtain ⟨j,hj⟩ := hAtlas
  obtain ⟨_,hb,_,_,hInvMap⟩ := A.tagged_stock_exact j
  have hEq : e.baseSet = (A.stockAt j).baseSet :=
    (congrArg (fun e' : Bundle.Trivialization G (π G Fbr) => e'.baseSet) hj.symm).trans hb
  have hOld : q∈(A.stockAt j).baseSet := hEq ▸ hBase
  have hp : w.proj = q := e.proj_symm_apply' hBase
  have hPhys : (H₁) w = (A.stockAt j).toOpenPartialHomeomorph.symm (q,g) :=
    (congrArg (fun e' : Bundle.Trivialization G (π G Fbr) =>
      (H₁) (e'.toOpenPartialHomeomorph.symm (q,g))) hj).symm.trans (hInvMap (q,g))
  let O := bookActualAnchoredPhaseBase P a (B.sectionAt j.val)
  let b : O := ⟨q,hOld⟩
  have hr : (ρa q).2 = t := by
    change (ρa (p_U (P.physical (z,t)))).2 = t
    rw [book_actual_anchored_band_readout_class]
    exact congrArg (Prod.snd : L₀×C → C) (P.physical.symm_apply_apply (z,t))
  have hc : ((A.chart j).orbit b).2 = t :=
    (congrArg (Prod.snd : Qa×C → C) ((A.chart j).baseExact b)).trans hr
  refine ⟨j,hOld,hj.symm,hp,w.snd.property.trans hp,?_,?_⟩
  · exact ((A.literal_fibre_chart_exact j q hOld ⟨(H₁) w,w.snd.property.trans hp⟩ g).2).trans hPhys.symm
  · exact (congrArg (fun u : U => μ u.val) hPhys).trans
      (((A.chart j).stock_trivialization_inverse_actual_moment b g).trans
        (congrArg (fun s : C => (0:Y)+s.val) hc))

end ActualRankTwoLiteralFibreBundleAudit

#print axioms BookActualBandLiteralFibre
#print axioms BookActualBandFibreTagTotal
#print axioms bookActualBandFibreTagEquiv
#print axioms bookActualBandFibreTagTopology
#print axioms bookActualBandFibreTagHomeo
#print axioms book_actual_band_fibre_tag_exact
#print axioms book_actual_band_fibre_tag_mk_inducing
#print axioms book_actual_band_fibre_tag_open_iff
#print axioms BookActualNativeFiniteAnchoredPhaseCover.taggedStockAt
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalFibreChart
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_fibre_chart_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalStockFiberBundle
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_stock_bundle_atlas_exact
#print axioms BookActualNativeFiniteAnchoredPhaseCover.stock_original_band_open_iff_chart_images
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_chart_image_eq_original
#print axioms BookActualNativeFiniteAnchoredPhaseCover.tagged_stock_atlas_recovers_old_topology
#print axioms ActualRankTwoLiteralFibreBundleAudit.audit_actual_tagged_stock_recovers_original_point
#print axioms ActualRankTwoLiteralFibreBundleAudit.audit_actual_tagged_stock_literal_fibre_marked_inverse

end Cannas.ActualBookNearbyFree

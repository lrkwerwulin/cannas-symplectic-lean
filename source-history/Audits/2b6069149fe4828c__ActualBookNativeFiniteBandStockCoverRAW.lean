import CannasHarness.Chapter30ActualNativeFiniteBandStockCover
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
open scoped ContDiff Manifold

namespace ActualRankTwoFiniteBandStockAudit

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
local notation "La" => (BookPhysicalMomentFibre μ hInv (0+a.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (0+a.val))
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "ρa" => (bookActualAnchoredOrbitBandReadoutHomeo P a)
local notation "IE" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IQ IV)
local instance actualRankTwoFiniteStockReferenceProduct :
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

/-- At an arbitrary original physical point, one actually
chosen finite stock chart retains its original orbit class,
and sees a true nonidentity left phase and exact inverse. -/
theorem audit_actual_finite_stock_original_positive_action
    (u : U) (g : G) (hg : g ≠ 1) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let v : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u
    ∃ j : ↥A.centers,
      let e := A.stockAt j
      u∈e.source ∧ v∈e.source ∧ (e u).1 = p_U u ∧
        e v = (p_U u,g*(e u).2) ∧ e v ≠ e u ∧
        e.toOpenPartialHomeomorph.symm (e v) = v ∧ ContMDiffOn IE IP ∞ e e.source := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let v : U := @SMul.smul G U₀ (inferInstance : SMul G U₀) g u
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.1 u
  let e := A.stockAt j
  let W := bookActualAnchoredPhasePhysicalOpen P a (B.sectionAt j.val) D.smoothMoment.continuous
  let z : W := ⟨u,hj⟩
  have h := (A.chart j).stock_trivialization_original_left g z
  have hv : v∈e.source := h.1
  have ha : e v = (p_U u,g*(e u).2) := h.2
  refine ⟨j,hj,hv,e.coe_fst hj,ha,?_,e.toOpenPartialHomeomorph.left_inv hv,
    (A.chart j).stock_trivialization_native.1⟩
  intro hEq
  have hp : g*(e u).2 = (e u).2 :=
    congrArg (Prod.snd : Q_U×G → G) (ha.symm.trans hEq)
  exact hg (mul_right_cancel (hp.trans (one_mul (e u).2).symm))

/-- The stock inverse at a true original clock class, for
any phase, is an actual physical representative of that class
at the original marked moment, not a point of a substitute bundle. -/
theorem audit_actual_finite_stock_inverse_original_marked_level (z : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let q := p_U (P.physical (z,t))
    ∃ j : ↥A.centers,
      let e := A.stockAt j
      let w := e.toOpenPartialHomeomorph.symm (q,g)
      q∈e.baseSet ∧ (q,g)∈e.target ∧ w∈e.source ∧
        p_U w = q ∧ e w = (q,g) ∧ μ w.val = 0+t.val ∧
        ContMDiffOn IP IE ∞ e.toOpenPartialHomeomorph.symm e.target := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let q := p_U (P.physical (z,t))
  obtain ⟨j,hj⟩ := A.stock_at_covers_original_band.2.1 q
  let e := A.stockAt j
  let O := bookActualAnchoredPhaseBase P a (B.sectionAt j.val)
  let b : O := ⟨q,hj⟩
  have hq : (q,g)∈e.target := e.mem_target.mpr hj
  have hr : (ρa q).2 = t := by
    change (ρa (p_U (P.physical (z,t)))).2 = t
    rw [book_actual_anchored_band_readout_class]
    exact congrArg (Prod.snd : L₀×C → C) (P.physical.symm_apply_apply (z,t))
  have hc : ((A.chart j).orbit b).2 = t :=
    (congrArg (Prod.snd : Qa×C → C) ((A.chart j).baseExact b)).trans hr
  have hm := (A.chart j).stock_trivialization_inverse_actual_moment b g
  exact ⟨j,hj,hq,e.map_target hq,e.proj_symm_apply hq,e.apply_symm_apply hq,
    hm.trans (congrArg (fun s : C => (0:Y)+s.val) hc),(A.chart j).stock_trivialization_native.2⟩

end ActualRankTwoFiniteBandStockAudit

#print axioms BookActualNativeAnchoredPhasePatch.stockCoordinates
#print axioms BookActualNativeAnchoredPhasePatch.stock_coordinates_projects_exact
#print axioms BookActualNativeAnchoredPhasePatch.stock_coordinates_inverse_write
#print axioms BookActualNativeAnchoredPhasePatch.stock_coordinates_inverse_moment
#print axioms BookActualNativeAnchoredPhasePatch.stock_coordinates_left
#print axioms BookActualNativeAnchoredPhasePatch.stockForward
#print axioms BookActualNativeAnchoredPhasePatch.stockInverse
#print axioms BookActualNativeAnchoredPhasePatch.stock_forward_on
#print axioms BookActualNativeAnchoredPhasePatch.stock_inverse_on
#print axioms BookActualNativeAnchoredPhasePatch.stock_functions_smooth
#print axioms BookActualNativeAnchoredPhasePatch.stockTrivialization
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_domains
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_native
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_value
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_inverse
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_inverse_actual_moment
#print axioms BookActualNativeAnchoredPhasePatch.stock_trivialization_original_left
#print axioms BookActualNativeFiniteAnchoredPhaseCover.stockAt
#print axioms BookActualNativeFiniteAnchoredPhaseCover.stock_at_covers_original_band
#print axioms BookActualNativeFiniteAnchoredPhaseCover.stock_at_covers_original_whole_reference_orbit
#print axioms ActualRankTwoFiniteBandStockAudit.audit_actual_finite_stock_original_positive_action
#print axioms ActualRankTwoFiniteBandStockAudit.audit_actual_finite_stock_inverse_original_marked_level

end Cannas.ActualBookNearbyFree

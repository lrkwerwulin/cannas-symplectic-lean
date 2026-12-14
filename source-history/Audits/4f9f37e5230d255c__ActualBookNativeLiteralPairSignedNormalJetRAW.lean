import CannasHarness.Chapter30ActualPairStraightSignedNormalJet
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

namespace ActualRankTwoLiteralPairStraightSignedJetAudit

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
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv 0 1)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local instance actualRankTwoLiteralPairStraightSignedJetReferenceProduct :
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
variable (hI : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (Inv.inv : G→G))
local notation "U" => (bookActualNativePhysicalBandOpens (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "L" =>
  (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

local notation "E_Q" => (H×Y)
local notation "fromAction" =>
  (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

local notation "IQ" => 𝓘(ℝ,H×Y)
local notation "IU₂" => (ModelWithCorners.prod IE IE)
local notation "Δ" => (BookActualNativeFiniteAnchoredPhaseCover.literalBandPairProjectionDifference
  (H:=H) (hInv:=hInv) (c:=(0:Y)) (r:=1) (hμ:=D.smoothMoment.continuous))

/-- A true original action pair at physical +e₀/3. Compare its
actual old inclusion range to the actual new normal derivative.
The original positive first-leg lift is sent to the NEGATIVE of the
true common chart jet, and this signed velocity is actually nonzero. -/
theorem audit_actual_literal_pair_signed_normal_jet (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    let z : L := fromAction (g,P.physical (x,t))
    ∃ (j : ↥A.centers)
      (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
      (w : A.literalBandPairStraightLocalPair j q)
      (hz : z ∈ A.literalFibrePairWindow j),
      let y := A.literalBandPairStraightLocalPairIntoAmbient j q w
      let Jn : E×E →L[ℝ] E_Q := mfderiv IU₂ IQ (A.literalBandPairStraightNormalReadout j q) y
      let KD : E_Q →L[ℝ] E_Q := mfderiv IQ IQ (chartAt E_Q q.val : Q_U → E_Q) (p_U z.val.1)
      let u := A.literalBandPairStockFirst j ⟨z,hz⟩
      let H₁ := A.literalBandStockHorizontalTangent j u
      let b : E_Q := (0,t.val)
      w.val = z ∧ A.literalBandPairStraightNormalReadout j q y = 0 ∧
      Jn = -(KD.comp (Δ z)) ∧
      Jn (H₁ b,0) = -(KD b) ∧ Jn (H₁ b,0) ≠ 0 ∧
      (A.literalBandPairInclusionTangent hMul hI D.smoothAction.continuous z).range = Jn.ker ∧
      μ z.val.1.val (0:Fin 2) = (1/3:ℝ) := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let z : L := fromAction (g,P.physical (x,t))
  obtain ⟨j,hj⟩ := A.literal_fibre_pair_stock_window_cover z
  have hu := ((A.literal_fibre_pair_window_membership j z).mp hj).1
  let O := bookActualAnchoredPhaseBase P a (B.sectionAt j.val)
  let q : O := ⟨p_U z.val.1,(A.stockAt j).mem_source.mp hu⟩
  let Cbase := bookActualPairCommonQuotientSource (X:=E_Q) O q
  have h₁ : p_U z.val.1 ∈ Cbase := book_actual_pair_common_quotient_center_mem (X:=E_Q) O q
  have h₂ : p_U z.val.2 ∈ Cbase := z.property ▸ h₁
  let w : A.literalBandPairStraightLocalPair j q := ⟨z,h₁,h₂⟩
  let y := A.literalBandPairStraightLocalPairIntoAmbient j q w
  let Jn : E×E →L[ℝ] E_Q := mfderiv IU₂ IQ (A.literalBandPairStraightNormalReadout j q) y
  let KD : E_Q →L[ℝ] E_Q := mfderiv IQ IQ (chartAt E_Q q.val : Q_U → E_Q) (p_U z.val.1)
  let u := A.literalBandPairStockFirst j ⟨z,hj⟩
  let H₁ := A.literalBandStockHorizontalTangent j u
  let b : E_Q := (0,t.val)
  have hn₀ : A.literalBandPairStraightNormalReadout j q y = 0 :=
    (A.literal_band_pair_straight_normal_zero_iff j q y).mpr z.property
  have hn : Jn = -(KD.comp (Δ z)) :=
    A.literal_band_pair_straight_normal_jet_on_original_pair j q w
  have hΔ : Δ z (H₁ b,0) = b := DFunLike.congr_fun
    (A.literal_band_pair_projection_difference_stock_sign j ⟨z,hj⟩).1 b
  have hsign : Jn (H₁ b,0) = -(KD b) := by
    rw [hn]
    change -(KD (Δ z (H₁ b,0))) = -(KD b)
    rw [hΔ]
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hb : b≠0 := by
    intro h
    have h' := congrArg (fun v : E_Q => v.2 (0:Fin 2)) h
    change t.val (0:Fin 2) = 0 at h'
    rw [ht] at h'
    norm_num at h'
  obtain ⟨Linv,hL,_⟩ := A.literal_band_pair_straight_quotient_chart_jet_inverse j q ⟨p_U z.val.1,h₁⟩
  have hL' : Linv.comp KD = ContinuousLinearMap.id ℝ E_Q := hL
  have hne : Jn (H₁ b,0)≠0 := by
    intro h0
    have h0' : -(KD b) = 0 := hsign.symm.trans h0
    have hz : KD b = 0 := neg_eq_zero.mp h0'
    exact hb ((DFunLike.congr_fun hL' b).symm.trans ((congrArg Linv hz).trans (map_zero Linv)))
  have hk : (A.literalBandPairInclusionTangent hMul hI D.smoothAction.continuous z).range = Jn.ker :=
    A.literal_band_pair_straight_normal_jet_kernel_actual_inclusion j q hMul hI D.smoothAction.continuous w
  have hm : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  exact ⟨j,q,w,hj,rfl,hn₀,hn,hsign,hne,hk,(congrArg (fun v : Y => v (0:Fin 2)) hm).trans ht⟩

end ActualRankTwoLiteralPairStraightSignedJetAudit

#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_restricted_base_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_original_projection_smooth_at
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_first_ambient_read_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_second_ambient_read_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightQuotientChartJet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_quotient_chart_has_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_quotient_chart_jet_restrict
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_quotient_chart_jet_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightNormalReadout
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightNormalJet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_has_jet
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLocalPair
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLocalPairIntoAmbient
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLocalPairQuotientPoint
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_jet_on_original_pair
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_jet_kernel
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_jet_kernel_actual_inclusion
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_jet_right_split
#print axioms ActualRankTwoLiteralPairStraightSignedJetAudit.audit_actual_literal_pair_signed_normal_jet

end Cannas.ActualBookNearbyFree

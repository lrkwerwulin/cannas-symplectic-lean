import CannasHarness.Chapter30ActualPairStraightAmbientZero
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

namespace ActualRankTwoLiteralPairStraightAudit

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
local instance actualRankTwoLiteralPairStraightReferenceProduct :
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
local notation "L" =>
  (BookActualBandLiteralFibrePair (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

local notation "E_Q" => (H×Y)
local notation "fromAction" =>
  (bookActualBandFibrePairFromAction (hInv:=hInv) (c:=(0:Y)) (r:=1) D.smoothMoment.continuous)

private theorem exists_small_nonzero_normal {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (T : Opens E') {x : E'} (hx : x∈T) (v : E') (hv : v≠0) :
    ∃ n : E', n≠0 ∧ x+n∈T := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp T.isOpen x hx
  let η : ℝ := ε/(2*‖v‖)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hp)
  let n : E' := η • v
  have hn : n≠0 := smul_ne_zero (ne_of_gt hη) hv
  have hnorm : ‖n‖ = ε/2 := by
    change ‖η • v‖ = ε/2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hη]
    change (ε/(2*‖v‖))*‖v‖ = ε/2
    rw [← div_div,div_mul_cancel₀ _ (ne_of_gt hp)]
  refine ⟨n,hn,hball ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,hnorm]
  exact half_lt_self hε

/-- Audit on the actual rank-two physical family: the real original
pair at the marked +e₀/3 moment has zero normal coordinate. The
same exact chart also contains an actually decoded nonzero normal
point at the same first-coordinate/phase readout, hence an actual
ambient pair outside the original equal-projection relation. -/
theorem audit_actual_literal_pair_straight_zero_and_nonzero (x : L₀) (g : G) :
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
      (w : A.literalBandPairStraightAmbientOpen j q),
      let e := A.literalBandPairStraightAmbientDiffeomorph j q
      w.val = z.val ∧ (e w).val.2 = 0 ∧
      μ z.val.1.val (0:Fin 2) = (1/3:ℝ) ∧ μ z.val.2.val (0:Fin 2) = (1/3:ℝ) ∧
      ∃ (n : E_Q) (off : A.literalBandPairStraightAmbientOpen j q),
        n≠0 ∧ (e off).val.1 = (e w).val.1 ∧
        (e off).val.2 = n ∧ p_U off.val.1 ≠ p_U off.val.2 := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let z : L := fromAction (g,P.physical (x,t))
  obtain ⟨j,q,w,hw,hzero⟩ := A.literal_band_pair_straight_chart_at_every_original_pair z
  let e := A.literalBandPairStraightAmbientDiffeomorph j q
  let y := e w
  let T := bookActualPairCommonQuotientTarget (X:=E_Q) (bookActualAnchoredPhaseBase P a (B.sectionAt j.val)) q
  let v : E_Q := (0,t.val)
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hv : v≠0 := by
    intro h
    have hc := congrArg (fun u : E_Q => u.2 (0:Fin 2)) h
    change t.val (0:Fin 2) = 0 at hc
    rw [ht] at hc
    norm_num at hc
  have hy : y.val.1.1∈T := y.property.1
  obtain ⟨n,hn,hnT⟩ := exists_small_nonzero_normal T hy v hv
  let N := bookActualPairNormalOpen (G:=G) T
  let p : N := ⟨(y.val.1,n),hy,hnT⟩
  let off := e.symm p
  have he : e off = p := e.apply_symm_apply p
  have he₁₀ : (e off).val.1 = p.val.1 := congrArg (fun w : N => w.val.1) he
  have he₁ : (e off).val.1 = y.val.1 := he₁₀.trans (show p.val.1 = y.val.1 from rfl)
  have he₂ : (e off).val.2 = n := congrArg (fun w : N => w.val.2) he
  have hd : p_U off.val.1 ≠ p_U off.val.2 := by
    intro heq
    exact hn (he₂.symm.trans ((A.literal_band_pair_straight_normal_zero_iff j q off).mpr heq))
  have hm₁ : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  have hm₂ : μ z.val.2.val = t.val := (hInv g z.val.1.val).trans hm₁
  exact ⟨j,q,w,hw,hzero,(congrArg (fun y : Y => y (0:Fin 2)) hm₁).trans ht,
    (congrArg (fun y : Y => y (0:Fin 2)) hm₂).trans ht,⟨n,off,hn,he₁,he₂,hd⟩⟩

end ActualRankTwoLiteralPairStraightAudit

#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightAmbientOpen
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_ambient_mem
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightAmbientDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_ambient_forward
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_ambient_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_normal_zero_iff
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_same_original_zero_slice
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_chart_at_every_original_pair
#print axioms bookActualPairAmbientOpen
#print axioms bookActualPairAmbientOpenProductDiffeomorph
#print axioms book_actual_pair_ambient_product_forward
#print axioms book_actual_pair_ambient_product_reverse
#print axioms bookActualPairNormalOpen
#print axioms book_actual_pair_normal_open_mem
#print axioms bookActualPairNormalRead
#print axioms bookActualPairNormalWrite
#print axioms book_actual_pair_normal_left_inverse
#print axioms book_actual_pair_normal_right_inverse
#print axioms book_actual_pair_normal_read_smooth
#print axioms book_actual_pair_normal_write_smooth
#print axioms bookActualPairNormalDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightPhysicalOpen
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_physical_mem
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightIntoStock
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightBase
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightPhase
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightWriteCoordinates
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLegRead
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLegWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_leg_left_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_leg_right_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_leg_read_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_straight_leg_write_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairStraightLegDiffeomorph
#print axioms bookActualPairCommonQuotientChart
#print axioms bookActualPairCommonQuotientSource
#print axioms bookActualPairCommonQuotientTarget
#print axioms book_actual_pair_common_quotient_chart_domains
#print axioms book_actual_pair_common_quotient_center_mem
#print axioms book_actual_pair_common_quotient_source_le
#print axioms bookActualPairCommonQuotientDiffeomorph
#print axioms book_actual_pair_common_quotient_diffeomorph_forward
#print axioms book_actual_pair_common_quotient_diffeomorph_inverse
#print axioms ActualRankTwoLiteralPairStraightAudit.audit_actual_literal_pair_straight_zero_and_nonzero

end Cannas.ActualBookNearbyFree

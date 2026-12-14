import CannasHarness.Chapter30ActualPairStraightIntrinsicZeroReparam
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

namespace ActualRankTwoLiteralPairIntrinsicZeroAudit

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
local instance actualRankTwoLiteralPairIntrinsicZeroReferenceProduct :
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
local notation "IA" => 𝓘(ℝ,V×E)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IR" => (ModelWithCorners.prod IQ IG)

/-- On the native OLD pair in an actual proper rank-two band, keep
its actual base coordinate and vary the two original phases freely.
The native zero-slice inverse returns precisely the two original
stock writes, and its actual ambient readout is the literal zero
section with the very same base and both phases. -/
theorem audit_actual_literal_pair_intrinsic_zero_varying_phases (x : L₀) (g : G) :
    letI := book_actual_native_action_const_smul D.smoothAction
    letI := bookActualTransportedLevelAtlas (F:=F) a P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
    letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
    letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
    let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
    let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
    letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
    let z : L := fromAction (g,P.physical (x,t))
    ∃ (j : ↥A.centers)
      (q : bookActualAnchoredPhaseBase P a (B.sectionAt j.val))
      (w : A.literalBandPairStraightLocalPair j q),
      let e := A.literalBandPairStraightAmbientDiffeomorph j q
      let ρ := A.literalBandPairIntrinsicZeroDiffeomorph j q hMul hI D.smoothAction.continuous
      w.val = z ∧ ρ.symm (ρ w) = w ∧
      μ z.val.1.val (0:Fin 2) = (1/3:ℝ) ∧
      ∀ g₁ g₂ : G,
        let p := ((ρ w).1,(g₁,g₂))
        let y := ρ.symm p
        y.val.val =
          (A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (p.1,g₁)),
            A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (p.1,g₂))) ∧
        (e (A.literalBandPairStraightLocalPairIntoAmbient j q y)).val =
          ((p.1.val,(g₁,g₂)),0) ∧ ρ y = p := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  letI := A.literalFibrePairInducedAtlas hMul hI D.smoothAction.continuous
  let z : L := fromAction (g,P.physical (x,t))
  obtain ⟨j,hj⟩ := A.literal_fibre_pair_stock_window_cover z
  have hu := ((A.literal_fibre_pair_window_membership j z).mp hj).1
  let O := bookActualAnchoredPhaseBase P a (B.sectionAt j.val)
  let q : O := ⟨p_U z.val.1,(A.stockAt j).mem_source.mp hu⟩
  let Cbase := bookActualPairCommonQuotientSource (X:=E_Q) O q
  let T := bookActualPairCommonQuotientTarget (X:=E_Q) O q
  have h₁ : p_U z.val.1 ∈ Cbase := book_actual_pair_common_quotient_center_mem (X:=E_Q) O q
  have h₂ : p_U z.val.2 ∈ Cbase := z.property ▸ h₁
  let w : A.literalBandPairStraightLocalPair j q := ⟨z,h₁,h₂⟩
  let ρ : Diffeomorph IA IR (A.literalBandPairStraightLocalPair j q) (T×(G×G)) ∞ :=
    A.literalBandPairIntrinsicZeroDiffeomorph j q hMul hI D.smoothAction.continuous
  let e := A.literalBandPairStraightAmbientDiffeomorph j q
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hm : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  refine ⟨j,q,w,rfl,ρ.symm_apply_apply w,(congrArg (fun u : Y => u (0:Fin 2)) hm).trans ht,?_⟩
  intro g₁ g₂
  let p : T×(G×G) := ((ρ w).1,(g₁,g₂))
  let y := ρ.symm p
  let o := A.literalBandPairStraightLocalPairIntoAmbient j q y
  let s := bookActualPairNormalZeroSection (G:=G) T p
  have he : o = e.symm s := A.literal_band_pair_intrinsic_zero_write_ambient j q p
  have he₀ : e o = s := (congrArg e he).trans (e.apply_symm_apply s)
  have hSame : y.val.val = (e.symm s).val :=
    congrArg (fun v : A.literalBandPairStraightAmbientOpen j q => v.val) he
  have hinv := A.literal_band_pair_straight_ambient_inverse j q s
  have ho : (e.symm s).val =
      (A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (p.1,g₁)),
        A.literalBandStockWrite j (A.literalBandPairStraightWriteCoordinates j q (p.1,g₂))) := by
    simpa only [s,bookActualPairNormalZeroSection,add_zero] using hinv
  exact ⟨hSame.trans ho,congrArg Subtype.val he₀,ρ.apply_symm_apply p⟩

end ActualRankTwoLiteralPairIntrinsicZeroAudit

#print axioms bookActualPairNormalZeroSection
#print axioms bookActualPairNormalZeroReadout
#print axioms book_actual_pair_normal_zero_readout_section
#print axioms book_actual_pair_normal_zero_section_readout_iff
#print axioms book_actual_pair_normal_zero_section_smooth
#print axioms book_actual_pair_normal_zero_readout_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairIntrinsicZeroRead
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairIntrinsicZeroWrite
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_read_ambient
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_write_ambient
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_left_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_right_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_read_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_intrinsic_zero_write_smooth
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairIntrinsicZeroDiffeomorph
#print axioms ActualRankTwoLiteralPairIntrinsicZeroAudit.audit_actual_literal_pair_intrinsic_zero_varying_phases

end Cannas.ActualBookNearbyFree

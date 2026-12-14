import CannasHarness.Chapter30ActualPairPhysicalNonlinearPhaseChart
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

namespace ActualRankTwoLiteralPairNonlinearPhaseChartAudit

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
local instance actualRankTwoLiteralPairNonlinearPhaseReferenceProduct :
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
variable [IsManifold 𝓘(ℝ,V) ∞ G]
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

/-- One actual marked original G-action pair at physical +e₀/3.
The chosen centers are the actual two physical stock phases.
Its genuine ambient chart gives both native centered phase
coordinates, the original common quotient chart value, and
literal normal zero. The actual physical inverse returns that
very original pair, not a point in a replacement carrier. -/
theorem audit_actual_literal_pair_nonlinear_centered_phases (x : L₀) (g : G) :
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
      (a₁ a₂ : G) (w : A.literalBandPairPhysicalPhaseOpen j q a₁ a₂),
      let e := A.literalBandPairPhysicalNonlinearPhaseDiffeomorph j q a₁ a₂
      w.val = z.val ∧
      μ z.val.1.val (0:Fin 2) = (1/3:ℝ) ∧
      (e w).val = ((chartAt E_Q q.val (p_U z.val.1),
        (chartAt V a₁ a₁,chartAt V a₂ a₂)),0) ∧
      ((e).symm (e w)).val = z.val := by
  letI := book_actual_native_action_const_smul D.smoothAction
  letI := bookActualTransportedLevelAtlas (F:=F) a P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) a P
  letI := bookActualNativeJointOrbitBandAtlas (H:=H) P
  letI := book_actual_native_joint_orbit_band_manifold (H:=H) P
  let B := bookActualTransportedNativePrincipalAtlas P a m Ω A₀ D K hMul
  let A := bookActualNativeProperFiniteAnchoredPhaseCover P a m Ω A₀ D K hMul hProper
  let z : L := fromAction (g,P.physical (x,t))
  obtain ⟨j,q,a₁,a₂,o,ho,h₁,h₂,hw⟩ := A.literal_band_pair_physical_phase_open_covers_original_pair z
  let T := bookActualPairCommonQuotientTarget (X:=E_Q)
    (bookActualAnchoredPhaseBase P a (B.sectionAt j.val)) q
  let w : A.literalBandPairPhysicalPhaseOpen j q a₁ a₂ := ⟨z.val,hw⟩
  let e := A.literalBandPairPhysicalNonlinearPhaseDiffeomorph j q a₁ a₂
  let io := A.literalBandPairPhysicalPhaseIntoAmbient j q a₁ a₂ w
  let d := A.literalBandPairStraightAmbientDiffeomorph j q
  have hi : io = o := Subtype.ext ho.symm
  have he : (d io).val = (d o).val := congrArg (fun v => (d v).val) hi
  have ha : (d o).val.1.1 = chartAt E_Q q.val (p_U z.val.1) := by
    have hx := congrArg (fun v : ((E_Q×(G×G))×E_Q) => v.1.1)
      (A.literal_band_pair_straight_ambient_forward j q o)
    change (d o).val.1.1 = chartAt E_Q q.val (p_U o.val.1) at hx
    exact hx.trans (congrArg (fun u : U×U => chartAt E_Q q.val (p_U u.1)) ho)
  have hn : (e w).val.2 = 0 :=
    (A.literal_band_pair_physical_nonlinear_phase_zero_iff j q a₁ a₂ w).mpr z.property
  have hp := book_actual_pair_normal_phase_diffeomorph_forward (V:=V) T a₁ a₂
    (A.literalBandPairPhysicalPhaseReadToModel j q a₁ a₂ w)
  change (e w).val = (((d io).val.1.1,
    (chartAt V a₁ (d io).val.1.2.1,chartAt V a₂ (d io).val.1.2.2)),(d io).val.2) at hp
  have hφ : (e w).val.1 = (chartAt E_Q q.val (p_U z.val.1),
      (chartAt V a₁ a₁,chartAt V a₂ a₂)) := by
    have h := congrArg (fun p : ((E_Q×(V×V))×E_Q) => p.1) hp
    rw [he,ha,← h₁,← h₂] at h
    exact h
  have ht : t.val (0:Fin 2) = (1/3:ℝ) := book_actual_marked_axis_clock_at _ _ _
  have hm : μ z.val.1.val = t.val := (P.clock x t).trans (zero_add _)
  exact ⟨j,q,a₁,a₂,w,rfl,(congrArg (fun w : Y => w (0:Fin 2)) hm).trans ht,
    Prod.ext hφ hn,congrArg Subtype.val ((e).symm_apply_apply w)⟩

end ActualRankTwoLiteralPairNonlinearPhaseChartAudit

#print axioms bookActualPairNormalPhaseOpenPartialChart
#print axioms bookActualPairNormalPhaseSource
#print axioms bookActualPairNormalPhaseTarget
#print axioms book_actual_pair_normal_phase_source_mem
#print axioms book_actual_pair_normal_phase_target_mem
#print axioms book_actual_pair_normal_phase_source_le
#print axioms book_actual_pair_normal_phase_native_forward
#print axioms book_actual_pair_normal_phase_native_inverse
#print axioms bookActualPairNormalPhaseDiffeomorph
#print axioms book_actual_pair_normal_phase_diffeomorph_forward
#print axioms book_actual_pair_normal_phase_diffeomorph_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalPhaseOpen
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_phase_open_mem
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalPhaseIntoAmbient
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalPhaseReadToModel
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalPhaseWriteFromModel
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_phase_read_left_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_phase_read_right_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalPhaseOriginalRestriction
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literalBandPairPhysicalNonlinearPhaseDiffeomorph
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_nonlinear_phase_forward
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_nonlinear_phase_inverse
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_nonlinear_phase_zero_iff
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_nonlinear_phase_on_original
#print axioms BookActualNativeFiniteAnchoredPhaseCover.literal_band_pair_physical_phase_open_covers_original_pair
#print axioms ActualRankTwoLiteralPairNonlinearPhaseChartAudit.audit_actual_literal_pair_nonlinear_centered_phases

end Cannas.ActualBookNearbyFree

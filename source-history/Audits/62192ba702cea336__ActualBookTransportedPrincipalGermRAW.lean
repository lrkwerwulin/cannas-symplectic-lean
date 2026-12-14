import CannasHarness.Chapter30ActualTransportedOriginalPrincipalGerm
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace RankTwoOriginalPrincipalAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ha : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private def t : ↥(bookActualClockOpens Y 1) := bookActualMarkedAxisClock (1/2) ha 1

variable {G E F H V M : Type*} [Group G] [TopologicalSpace M] [T2Space M] [MulAction G M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (c+t.val))
local notation "Qt" => (BookPhysicalMomentQuotient μ hInv (c+t.val))
local notation "q" => (bookBandOrbitClass G : Lt → Qt)
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IY" => 𝓘(ℝ,Y)
local notation "IV" => 𝓘(ℝ,V)
local notation "IN" => 𝓘(ℝ,F×Y)
local instance bookActualRankTwoPrincipalAuditProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv c × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv c) Y (↥(bookActualClockOpens Y 1))

/-- The true rank-two physical level has a centered genuine
local section and smooth actual phase at the original point.
The literal quotient projection has exactly the genuine orbit
image as native kernel. No target orbit atlas or sections occur
as hypotheses. -/
theorem audit_rank_two_actual_centered_principal_tangent
    (m : Y ≃L[ℝ] V) (P : BookActualMomentBandHomeo μ hInv c 1)
    (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (hFree₀ : ∀ (g : G) (z : L₀), g • z = z → g = 1)
    (hμ : ContMDiff IE IY ∞ μ)
    (hF : ContMDiff IN IE ∞ (bookActualPhysicalBandAmbient P))
    (hB : let U : Opens M := ⟨μ ⁻¹' Metric.ball c 1,Metric.isOpen_ball.preimage hμ.continuous⟩
      ContMDiff IE IF ∞ (fun y : U => (P.physical.symm y).1))
    (hAct : ContMDiff ((IV).prod IE) IE ∞ (fun z : G×M => z.1 • z.2))
    (y : Lt)
    (hΩ : ∀ v : E, (∀ w : E, Ω y.val ![v,w] = 0) → v = 0)
    (hHam : ∀ (a : Y) (v : E),
      Ω y.val ![bookActualMarkedAmbientOrbitJet (G:=G) (E:=E) m y.val a,v] =
        ∑ k, a k * (show Y from mfderiv IE IY μ y.val v) k) :
    letI := bookActualTransportedLevelAtlas (F:=F) t P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
    let hFree := book_actual_transported_level_free t P hFree₀
    ∃ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G y,
      μ y.val = c + Pi.single 1 (1/2:ℝ) ∧
      S.lift ⟨q y,S.memCenter⟩ = y ∧ S.phaseGerm hFree y = 1 ∧
      ContMDiffAt IF ((IV).prod IH) ∞ (fun z : Lt => (S.phaseGerm hFree z,q z)) y ∧
      (mfderiv IF IH q y : F →L[ℝ] H).ker =
        (bookActualTransportedMarkedOrbitJet (F:=F) t P m y).range := by
  letI := bookActualTransportedLevelAtlas (F:=F) t P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) t P
  obtain ⟨S,hS,hK⟩ := book_actual_transported_original_principal_germ t P m Ω A₀ hFree₀ hμ hF hB hAct y hΩ hHam
  exact ⟨S,y.property,S.center,S.phase_germ_center _,hS,hK⟩

end RankTwoOriginalPrincipalAudit

section PhaseAudit
variable {G E H X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] [ChartedSpace E X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
theorem audit_same_open_actual_phase_readout
    (x : X) (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
    (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)
    (u : G×S.base) :
    let z := S.phaseHomeomorph hFree u
    z.val = u.1 • S.lift u.2 ∧ S.phase hFree z = u.1 ∧ S.baseReadout z = u.2 := by
  have h := (S.phaseHomeomorph hFree).symm_apply_apply u
  exact ⟨rfl,congrArg Prod.fst h,congrArg Prod.snd h⟩
end PhaseAudit

#print axioms book_actual_fixed_orbit_class_smul
#print axioms book_actual_fixed_orbit_centered_section
#print axioms BookActualCenteredOrbitSection.germ_center
#print axioms BookActualCenteredOrbitSection.germ_smooth_at
#print axioms BookActualCenteredOrbitSection.germ_projection
#print axioms BookActualCenteredOrbitSection.base_readout_continuous
#print axioms BookActualCenteredOrbitSection.phase_spec
#print axioms BookActualCenteredOrbitSection.phase_unique
#print axioms BookActualCenteredOrbitSection.phase_center
#print axioms BookActualCenteredOrbitSection.phase_continuous
#print axioms BookActualCenteredOrbitSection.phaseHomeomorph
#print axioms book_actual_native_local_smooth_left_inverse
#print axioms book_actual_phase_triangular_jet_block
#print axioms BookActualCenteredOrbitSection.phase_germ_action
#print axioms BookActualCenteredOrbitSection.phase_product_germ_smooth_at
#print axioms BookActualCenteredOrbitSection.projection_jet_kernel_eq_orbit
#print axioms book_actual_transported_level_free
#print axioms book_actual_transported_level_action_smooth
#print axioms book_actual_transported_original_principal_germ
#print axioms RankTwoOriginalPrincipalAudit.audit_rank_two_actual_centered_principal_tangent
#print axioms audit_same_open_actual_phase_readout
end Cannas.ActualBookNearbyFree

import CannasHarness.Chapter30ActualTransportedWholePrincipalPatch
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1570000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoWholePhaseAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_neg_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private abbrev clock := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)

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
local notation "Lt" => (BookPhysicalMomentFibre μ hInv (0+clock.val))
local notation "i₀" => (Subtype.val : L₀ → M)
local notation "p" => (bookBandOrbitClass G : Lt → BookPhysicalMomentQuotient μ hInv (0+clock.val))
local notation "IF" => 𝓘(ℝ,F)
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IH)
local instance bookActualRankTwoWholePhaseProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- On the nonzero negative marked physical level, the inverse
phase is a smooth function on all of the exact saturation;
the same effective group translation reads out the original
orbit projection and phase, not just their jets at the center. -/
theorem audit_actual_rank_two_negative_half_whole_saturation
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2)) (y : Lt) :
    letI := bookActualTransportedLevelAtlas (F:=F) clock P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
    let hFree := book_actual_transported_level_free clock P D.freeReference
    ∃ S : BookActualCenteredOrbitSection (E:=F) (H:=H) G y,
      ∃ e : Diffeomorph IP IF (G × S.base) S.saturation ∞,
        ContMDiff IF IV ∞ (S.phase hFree) ∧
        (∀ z : S.saturation, e.symm z = (S.phase hFree z,S.baseReadout z)) ∧
        ∀ (g : G) (a : G×S.base),
          p (e (g*a.1,a.2)).val = a.2.val ∧
          (e (g*a.1,a.2)).val = g • (e a).val := by
  letI := bookActualTransportedLevelAtlas (F:=F) clock P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
  let hFree := book_actual_transported_level_free clock P D.freeReference
  obtain ⟨S,e,_,hInvPhase,hClass,hAct⟩ :=
    book_actual_transported_whole_native_principal_patch P clock m Ω A₀ D K hMul y
  refine ⟨S,e,?_,hInvPhase,?_⟩
  · have he : (Prod.fst ∘ e.symm) = S.phase hFree := by
      funext z
      exact congrArg Prod.fst (hInvPhase z)
    rw [← he]
    exact contMDiff_fst.comp e.symm.contMDiff
  · intro g a
    exact ⟨hClass (g*a.1,a.2),hAct g a⟩

end ActualRankTwoWholePhaseAudit

section SameSectionAudit
variable {G E H X V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [TopologicalSpace G] [ChartedSpace V G] [T2Space X] [CompactSpace G] [ContinuousSMul G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "IX" => 𝓘(ℝ,E)
local notation "IQ" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)

/-- Two arbitrary points of the same saturated open: no relation
to the original chosen center is imposed on either point. -/
theorem audit_two_arbitrary_saturation_points_exact_phase_recenter
    {x : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
    (hFree : ∀ (g : G) (w : X), g • w = w → g = 1)
    (hA : ContMDiff ((IV).prod IX) IX ∞ (fun z : G×X => z.1 • z.2))
    (hp : ContMDiff IX IQ ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2))
    (hO : ∀ z : S.saturation,
      Injective (mfderiv IV IX (fun g : G => g • z.val) (1:G) : V →L[ℝ] E))
    (z w : S.saturation) :
    S.phase hFree w = (S.recenterAtSameBase hFree hA z).phase hFree w * S.phase hFree z ∧
      ContMDiffAt IX IV ∞ (S.phase hFree) w := by
  exact ⟨S.phase_eq_recentered_mul hFree hA z w,(S.whole_phase_smooth hFree hA hp hMul hO) w⟩
end SameSectionAudit

open BookActualCenteredOrbitSection
#print axioms recenterAtSameBase
#print axioms phase_eq_recentered_mul
#print axioms whole_phase_smooth
#print axioms whole_base_readout_smooth
#print axioms wholePhaseDiffeomorph
#print axioms whole_phase_diffeomorph_at
#print axioms whole_phase_diffeomorph_projection_action
#print axioms book_actual_transported_native_orbit_derivative_injective
#print axioms book_actual_transported_whole_native_principal_patch
#print axioms ActualRankTwoWholePhaseAudit.audit_actual_rank_two_negative_half_whole_saturation
#print axioms audit_two_arbitrary_saturation_points_exact_phase_recenter

end Cannas.ActualBookNearbyFree

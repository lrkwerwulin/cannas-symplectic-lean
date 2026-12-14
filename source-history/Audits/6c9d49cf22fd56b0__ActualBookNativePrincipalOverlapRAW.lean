import CannasHarness.Chapter30ActualTransportedNativePrincipalOverlap
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoNativePrincipalOverlapAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem one_third_mem : |(1/3:ℝ)| < (1:ℝ) := by norm_num
private abbrev clock := bookActualMarkedAxisClock (1/3) one_third_mem (0:Fin 2)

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
local notation "IH" => 𝓘(ℝ,H)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IV IH)
local instance bookActualRankTwoOverlapProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- At the actual common class of two distinct physical centers
x and k·x, in the real rank-two signed family at nonzero clock,
the gauge is exactly k⁻¹, and forward/reverse transitions are
a ↦ a k⁻¹ and a ↦ a k on the nonempty common original fibre.
This actively detects reversing the gauge convention. -/
theorem audit_actual_rank_two_distinct_centers_overlap
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2))
    (x : Lt) (k : G) (hk : k ≠ 1) :
    letI := bookActualTransportedLevelAtlas (F:=F) clock P
    letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
    let hFree := book_actual_transported_level_free clock P D.freeReference
    x ≠ k • x ∧
    ∃ (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G x)
      (T : BookActualCenteredOrbitSection (E:=F) (H:=H) G (k • x))
      (q : S.overlapBase T)
      (ψ : Diffeomorph IP IP (G × S.overlapBase T) (G × S.overlapBase T) ∞),
       q.val = p x ∧ S.overlapGauge T hFree q = k⁻¹ ∧
       (ψ (1,q)).1 ≠ 1 ∧
       ∀ a : G, ψ (a,q) = (a*k⁻¹,q) ∧ ψ.symm (a,q) = (a*k,q) := by
  letI := bookActualTransportedLevelAtlas (F:=F) clock P
  letI := bookActualTransportedFixedOrbitAtlas (H:=H) clock P
  let hFree := book_actual_transported_level_free clock P D.freeReference
  obtain ⟨S,T,_,_,ψ,_,_,_,hψ,_⟩ :=
    book_actual_transported_two_native_principal_overlap P clock m Ω A₀ D K hMul x (k • x)
  have hclass : p (k • x) = p x := book_actual_fixed_orbit_class_smul G k x
  have ht : p x ∈ T.base := hclass ▸ T.memCenter
  let q : S.overlapBase T := ⟨p x,S.memCenter,ht⟩
  have hS : S.lift (Opens.inclusion inf_le_left q) = x := S.center
  have hT : T.lift (Opens.inclusion inf_le_right q) = k • x := by
    have hh : Opens.inclusion inf_le_right q = (⟨p (k • x),T.memCenter⟩ : T.base) :=
      Subtype.ext hclass.symm
    rw [hh]
    exact T.center
  have hτ := S.overlap_gauge_spec T hFree q
  rw [hS,hT,← mul_smul] at hτ
  have hi := hFree _ x hτ
  have hval : S.overlapGauge T hFree q = k⁻¹ := calc
    _ = (S.overlapGauge T hFree q * k) * k⁻¹ := by simp [mul_assoc]
    _ = k⁻¹ := by rw [hi,one_mul]
  refine ⟨fun he => hk (hFree k x he.symm),S,T,q,ψ,rfl,hval,?_,?_⟩
  · rw [(hψ (1,q)).1,hval]
    intro he
    change 1*k⁻¹ = 1 at he
    rw [one_mul] at he
    exact hk (by simpa only [inv_inv,inv_one] using congrArg Inv.inv he)
  · intro a
    have h := hψ (a,q)
    constructor
    · exact h.1.trans (by rw [hval])
    · exact h.2.1.trans (by rw [hval,inv_inv])

end ActualRankTwoNativePrincipalOverlapAudit

section LiteralRestrictionAudit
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

/-- The genuine restricted map to the common open is literally
the same fixed full chart when included into its saturation. -/
theorem audit_exact_overlap_restricts_original_whole_chart
    {x y : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
    (T : BookActualCenteredOrbitSection (E:=E) (H:=H) G y)
    (hFree : ∀ (g : G) (w : X), g • w = w → g = 1)
    (hA : ContMDiff ((IV).prod IX) IX ∞ (fun z : G×X => z.1 • z.2))
    (hp : ContMDiff IX IQ ∞ (bookBandOrbitClass G : X → BookBandOrbitQuotient G X))
    (hMul : ContMDiff ((IV).prod IV) IV ∞ (fun a : G×G => a.1*a.2))
    (hO : ∀ z : S.saturation,
      Injective (mfderiv IV IX (fun g : G => g • z.val) (1:G) : V →L[ℝ] E))
    (a : G × S.overlapBase T) (z : bookNativeOrbitPreimage G (S.overlapBase T)) :
    let hS := S.whole_phase_smooth hFree hA hp hMul hO
    let ho : S.overlapBase T ≤ S.base := inf_le_left
    let restr := S.restrictedPhaseDiffeomorph hFree hA hp hS ho
    let incl := Opens.inclusion (S.orbit_preimage_le_saturation ho)
    let orig := S.wholePhaseDiffeomorph hFree hA hp hMul hO
    (bookNativeOrbitPreimage G (S.overlapBase T) = S.saturation ⊓ T.saturation) ∧
    incl (restr a) = orig (a.1,Opens.inclusion ho a.2) ∧
    (restr.symm z).1 = (orig.symm (incl z)).1 ∧
    Opens.inclusion ho (restr.symm z).2 = (orig.symm (incl z)).2 := by
  exact ⟨S.overlap_preimage_eq T,
    S.restricted_phase_diffeomorph_commutes_whole hFree hA hp
      (S.whole_phase_smooth hFree hA hp hMul hO) hMul hO inf_le_left a z⟩
end LiteralRestrictionAudit

open BookActualCenteredOrbitSection
#print axioms bookNativeOrbitPreimage
#print axioms book_native_orbit_preimage_mono
#print axioms overlapBase
#print axioms overlap_preimage_eq
#print axioms overlap_preimage_mem
#print axioms orbit_preimage_le_saturation
#print axioms restrictedPhaseMap
#print axioms restricted_phase_class
#print axioms overlapSectionPoint
#print axioms overlapGauge
#print axioms overlap_gauge_spec
#print axioms overlap_phase_right_product
#print axioms restrictedPhaseDiffeomorph
#print axioms overlap_gauge_smooth
#print axioms overlapDiffeomorph
#print axioms overlap_diffeomorph_at
#print axioms overlap_diffeomorph_symm_at
#print axioms overlap_diffeomorph_same_point
#print axioms overlap_diffeomorph_left_action
#print axioms restricted_phase_diffeomorph_commutes_whole
#print axioms book_actual_transported_two_native_principal_overlap
#print axioms ActualRankTwoNativePrincipalOverlapAudit.audit_actual_rank_two_distinct_centers_overlap
#print axioms audit_exact_overlap_restricts_original_whole_chart

end Cannas.ActualBookNearbyFree

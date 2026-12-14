import CannasHarness.Chapter30ActualReferenceOpenClockHessian
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoTopHessianAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_pos_mem : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem half_neg_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem half_pos_ne : (1/2:ℝ) ≠ 0 := by norm_num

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
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv 0)
local notation "i₀" => (Subtype.val : L₀ → M)
local instance bookActualRankTwoHessianProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

variable {n : ℕ}
local notation "TopA" => (H [⋀^BookTopPairSlots n]→L[ℝ] ℝ)
local instance bookActualRankTwoHessianFirstOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedAddCommGroup
local instance bookActualRankTwoHessianFirstOperatorScalar :
    NormedSpace ℝ (Y →L[ℝ] TopA) := ContinuousLinearMap.toNormedSpace
local instance bookActualRankTwoHessianSecondOperatorGroup :
    NormedAddCommGroup (Y →L[ℝ] (Y →L[ℝ] TopA)) := ContinuousLinearMap.toNormedAddCommGroup

/-- At the literal negative half-clock the rank-two genuine actual
mixed derivative in the two distinct positive axes is both ordered
mixed curvature terms, and the swapped direction agrees. -/
theorem audit_rank_two_negative_half_two_axis_hessian
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) :
    let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    let e₀ : Y := Pi.single (0:Fin 2) (1:ℝ)
    let e₁ : Y := Pi.single (1:Fin 2) (1:ℝ)
    let Φ := bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b y.val
    let DΦ := fun x : Y => fderiv ℝ Φ x
    let HΦ := fderiv ℝ DΦ t.val
    let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val
    HasFDerivAt DΦ (bookActualCanonicalReferenceTopClockHessian (n:=2) P Ω A₀
      (1/2) half_pos_mem b y.val t.val) t.val ∧
    ContinuousOn (fun x : Y => fderiv ℝ DΦ x) (bookActualClockOpens Y 1 : Set Y) ∧
    HΦ e₀ e₁ =
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some 1) else B (some 0)) +
      bookActualMixedNormalizedTopExterior (fun k : Fin 2 => if k=0 then B (some 0) else B (some 1)) ∧
    HΦ e₀ e₁ = HΦ e₁ e₀ := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  have hd := book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y t
  have hc := book_actual_canonical_reference_top_open_clock_second_fderiv_continuousOn (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y
  have hs := book_actual_canonical_reference_top_open_clock_second_fderiv_symmetric (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y t (Pi.single (0:Fin 2) (1:ℝ))
      (Pi.single (1:Fin 2) (1:ℝ))
  refine ⟨hd,hc,?_,hs⟩
  change (fderiv ℝ (fun z : Y =>
    fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b y.val) z) t.val)
    (Pi.single (0:Fin 2) (1:ℝ)) (Pi.single (1:Fin 2) (1:ℝ)) = _
  rw [hd.fderiv]
  exact book_actual_signed_top_clock_hessian_two_coordinate_axes
    (bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val)
    t.val (0:Fin 2) 1

/-- The identical original family with one pair is affine, hence
the entire actual normed second derivative operator is zero at
the same nonzero physical clock. -/
theorem audit_rank_two_negative_half_one_pair_hessian_zero
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) :
    let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    let Φ := bookActualCanonicalReferenceTopOpenClockMap (n:=1) P Ω A₀ b y.val
    fderiv ℝ (fun z : Y => fderiv ℝ Φ z) t.val = 0 := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  change fderiv ℝ (fun z : Y =>
    fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=1) P Ω A₀ b y.val) z) t.val = 0
  rw [(book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt (n:=1)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y t).fderiv]
  exact book_actual_signed_top_clock_hessian_one_zero
    (bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val) t.val

end ActualRankTwoTopHessianAudit

#print axioms bookActualSignedTopClockHessian
#print axioms book_actual_signed_top_clock_derivative_hasFDerivAt
#print axioms book_actual_signed_top_clock_hessian_apply
#print axioms book_actual_signed_top_clock_hessian_continuous
#print axioms book_actual_signed_top_clock_hessian_symmetric
#print axioms book_actual_signed_top_clock_hessian_one_zero
#print axioms book_actual_signed_top_clock_hessian_two_coordinate_axes
#print axioms bookActualCanonicalReferenceTopClockHessian
#print axioms book_actual_canonical_reference_top_open_clock_hasSecondFDerivAt
#print axioms book_actual_canonical_reference_top_open_clock_second_fderiv_continuousOn
#print axioms book_actual_canonical_reference_top_open_clock_second_fderiv_symmetric
#print axioms ActualRankTwoTopHessianAudit.audit_rank_two_negative_half_two_axis_hessian
#print axioms ActualRankTwoTopHessianAudit.audit_rank_two_negative_half_one_pair_hessian_zero

end Cannas.ActualBookNearbyFree

import CannasHarness.Chapter30ActualReferenceClockFrechetTransition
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

namespace ActualRankTwoTopFrechetAudit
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
local instance bookActualRankTwoFrechetProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- The negative second half-clock belongs to the real rank-two
space. The derivative is an actual bounded linear map on both
coordinates; the off-axis evaluation recovers both signed curvatures. -/
theorem audit_rank_two_negative_half_full_frechet_off_axis
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) :
    let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    let u : Y := fun j => if j=0 then 1 else -1
    let Φ := bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b y.val
    let L := bookActualCanonicalReferenceTopClockDerivative (n:=2) P Ω A₀ (1/2) half_pos_mem b y.val
      t.val
    let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val
    HasFDerivAt Φ L t.val ∧
      ContinuousOn (fun x : Y => fderiv ℝ Φ x) (bookActualClockOpens Y 1 : Set Y) ∧
      (fderiv ℝ Φ t.val) u =
        bookActualTopLineVariation (n:=2)
          (bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀) b y.val)
          (-B (some 0) + B (some 1)) := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  let u : Y := fun j => if j=0 then 1 else -1
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val
  have hD := book_actual_canonical_reference_top_open_clock_hasFDerivAt (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y t
  have hC := book_actual_canonical_reference_top_open_clock_fderiv_continuousOn (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y
  have hU := book_actual_canonical_reference_top_clock_derivative_apply (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b y t u
  have hB : bookActualCanonicalReferenceSignedClockTangent P Ω A₀ (1/2) half_pos_mem b y.val u =
      -B (some 0) + B (some 1) := by
    simp [bookActualCanonicalReferenceSignedClockTangent,Fin.sum_univ_two,u,B]
    simpa only [B,one_div] using (neg_one_smul ℝ (B (some (0:Fin 2))))
  refine ⟨hD,hC,?_⟩
  rw [hD.fderiv]
  exact hU.trans (congrArg (bookActualTopLineVariation (n:=2) _) hB)

/-- Actual derivative in two true reference charts at the same
native quotient point: a transition determinant −1 reverses the
full clock derivative's signed ordered-frame reading. -/
theorem audit_rank_two_actual_overlap_frechet_negative_determinant
    [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)]
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b b' : Q₀) (y : (chartAt H b).target)
    (hy' : (chartAt H b).symm y.val ∈ (chartAt H b').source)
    (t : ↥(bookActualClockOpens Y 1)) (u : Y) (e : Module.Basis (BookTopPairSlots 2) ℝ H)
    (hDet : LinearMap.det (fderiv ℝ ((chartAt H b' : Q₀ → H) ∘
      ((chartAt H b).symm : H → Q₀)) y.val).toLinearMap = -1) :
    let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
    (fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b y.val) t.val) u e =
      -((fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b' (T y.val))
        t.val) u e) := by
  let T := (chartAt H b' : Q₀ → H) ∘ ((chartAt H b).symm : H → Q₀)
  let L := fderiv ℝ T y.val
  let A := (fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b' (T y.val)) t.val) u
  have h := book_actual_canonical_reference_top_fderiv_true_transition (n:=2)
    P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne b b' y hy' t u
  have hE := congrArg (fun z : H [⋀^BookTopPairSlots 2]→L[ℝ] ℝ => z e) h
  change (fderiv ℝ (bookActualCanonicalReferenceTopOpenClockMap (n:=2) P Ω A₀ b y.val) t.val) u e =
    (A.compContinuousLinearMap L) e at hE
  change LinearMap.det L.toLinearMap = -1 at hDet
  change _ = -A e
  rw [hE,book_actual_normalized_top_fixed_basis_determinant A e L,hDet,neg_one_mul]

end ActualRankTwoTopFrechetAudit

#print axioms bookActualTopClockWeightDerivative
#print axioms book_actual_top_clock_weight_hasFDerivAt
#print axioms bookActualSignedTopClockTensor
#print axioms bookActualSignedTopClockDerivative
#print axioms book_actual_signed_top_clock_hasFDerivAt
#print axioms book_actual_signed_top_clock_derivative_continuous
#print axioms bookActualCanonicalReferenceTopOpenClockMap
#print axioms book_actual_canonical_reference_top_open_clock_apply
#print axioms bookActualCanonicalReferenceTopClockDerivative
#print axioms book_actual_canonical_reference_top_open_clock_hasFDerivAt
#print axioms book_actual_canonical_reference_top_open_clock_fderiv_continuousOn
#print axioms book_actual_canonical_reference_top_clock_derivative_apply
#print axioms book_actual_signed_top_clock_derivative_linear_change
#print axioms book_actual_canonical_reference_top_clock_derivative_true_transition
#print axioms book_actual_canonical_reference_top_fderiv_true_transition
#print axioms ActualRankTwoTopFrechetAudit.audit_rank_two_negative_half_full_frechet_off_axis
#print axioms ActualRankTwoTopFrechetAudit.audit_rank_two_actual_overlap_frechet_negative_determinant

end Cannas.ActualBookNearbyFree

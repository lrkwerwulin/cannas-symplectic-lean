import CannasHarness.Chapter30ActualReferenceTopSignedTransition
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1850000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoTopChartAudit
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
local instance bookActualRankTwoTopAuditBandProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- In actual top degree four, evaluate on the same literal
reference basis at a true negative marked half clock. The
alternating exterior carries normalization 2^2·2!=8. -/
theorem audit_rank_two_canonical_top_four_signed_clock
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) (e : Module.Basis (BookTopPairSlots 2) ℝ H) :
    let p := bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ (1/2) half_pos_mem b y.val e
    p.totalDegree ≤ 2 ∧ bookTopNormalizingFactor 2 = (1/8:ℝ) ∧
    MvPolynomial.eval (Pi.single (1:Fin 2) (-1/2:ℝ)) p =
      bookActualCanonicalTransportedTopInChart P 2 (bookActualMarkedAxisClock (-1/2) half_neg_mem 1)
        Ω A₀ b y.val e := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  obtain ⟨hDegree,hFamily⟩ := book_actual_canonical_reference_chart_top_polynomial P m Ω A₀ D K
    (1/2) half_pos_mem half_pos_ne b y (e : BookTopPairSlots 2 → H)
  have hNorm : bookTopNormalizingFactor 2 = (1/8:ℝ) := by
    norm_num [bookTopNormalizingFactor,Nat.factorial]
  exact ⟨hDegree,hNorm,(hFamily t).2⟩

end ActualRankTwoTopChartAudit

section ActualOverlapAudit
variable {ι G E F H M : Type*} [Fintype ι] [DecidableEq ι] [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv c)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv c)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv c)]
  (P : BookActualMomentBandHomeo μ hInv c r)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv c)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv c)

/-- The same full polynomial on a genuine sign-reversing overlap
changes sign, rather than agreement as absolute values. -/
theorem audit_actual_reference_overlap_negative_one {n : ℕ}
    (Ω : BookNativeTwoForm E M) (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (a : ℝ) (ha : |a| < r) (b b' : Q₀) (y : H)
    (hy : y ∈ (chartAt H b).target)
    (hy' : (chartAt H b).symm y ∈ (chartAt H b').source)
    (e : Module.Basis (BookTopPairSlots n) ℝ H)
    (hDet : LinearMap.det (fderiv ℝ ((chartAt H b' : Q₀ → H) ∘
      ((chartAt H b).symm : H → Q₀)) y).toLinearMap = -1) :
    bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b y e =
      -bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b'
        (chartAt H b' ((chartAt H b).symm y)) e := by
  have h := book_actual_canonical_reference_top_polynomial_true_transition P Ω A₀ a ha b b' y hy hy' e
  change bookActualCanonicalReferenceTopChartPolynomial P Ω A₀ a ha b y e =
    MvPolynomial.C (LinearMap.det (fderiv ℝ ((chartAt H b' : Q₀ → H) ∘
      ((chartAt H b).symm : H → Q₀)) y).toLinearMap) * _ at h
  simpa only [hDet,map_neg,map_one,neg_one_mul,Function.comp_apply] using h

end ActualOverlapAudit

#print axioms bookTopNormalizingFactor
#print axioms bookActualMixedNormalizedTopExterior
#print axioms book_actual_mixed_normalized_top_exterior_apply
#print axioms book_actual_mixed_normalized_top_exterior_pullback
#print axioms book_actual_mixed_normalized_top_sum_expansion
#print axioms bookActualSignedTopFramePolynomial
#print axioms book_actual_signed_top_frame_polynomial_degree
#print axioms book_actual_signed_top_frame_polynomial_eval
#print axioms book_actual_canonical_reference_chart_affine_coefficients
#print axioms book_actual_canonical_reference_chart_top_polynomial
#print axioms book_actual_native_chart_two_true_transition
#print axioms book_actual_normalized_top_fixed_basis_determinant
#print axioms book_actual_signed_top_frame_polynomial_linear_change
#print axioms book_actual_canonical_reference_top_polynomial_true_transition
#print axioms ActualRankTwoTopChartAudit.audit_rank_two_canonical_top_four_signed_clock
#print axioms audit_actual_reference_overlap_negative_one
end Cannas.ActualBookNearbyFree

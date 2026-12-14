import CannasHarness.Chapter30ActualCanonicalAxisCurvatureRegularity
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

namespace RankTwoActualCanonicalAxisAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem half_pos_mem : |(1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem half_neg_mem : |(-1/2:ℝ)| < (1:ℝ) := by norm_num
private theorem half_pos_ne : (1/2:ℝ) ≠ 0 := by norm_num
private theorem half_neg_ne : (-1/2:ℝ) ≠ 0 := by norm_num

variable {G E F H M V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [MulAction G M]
  [TopologicalSpace G] [ChartedSpace V G] [CompactSpace G]
variable {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x) = μ x}
variable [ChartedSpace F (BookPhysicalMomentFibre μ hInv 0)]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv 0)]
  [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)]
  (P : BookActualMomentBandHomeo μ hInv 0 1)
local notation "L₀" => (BookPhysicalMomentFibre μ hInv 0)
local notation "Q₀" => (BookPhysicalMomentQuotient μ hInv 0)
local notation "p₀" => (bookBandOrbitClass G : L₀ → Q₀)
local notation "i₀" => (Subtype.val : L₀ → M)
local instance bookActualRankTwoAxisAuditBandProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- Actual rank-two negative clock checks the sign relative to the
canonical reference, and the descended coefficient itself has
the literal pullback, smoothness and signed closedness. -/
theorem audit_rank_two_actual_canonical_negative_axis
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (hΩs : BookNativeTwoSmoothInCharts Ω) (hΩd : BookNativeTwoClosedInCharts Ω)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ) :
    let γ := bookActualCanonicalAxisCurvature P Ω A₀ (1/2) half_pos_mem
    let Ω₀ := bookActualCanonicalReferenceTwoTensor P Ω A₀
    let tn := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    bookNativeTwoPullback (E:=F) (F:=H) p₀ (γ 1) = κ 1 ∧
      BookNativeTwoSmoothInCharts (γ 1) ∧ BookNativeTwoClosedInCharts (γ 1) ∧
      bookActualCanonicalNativeTransportedTwoTensor tn P Ω A₀ = Ω₀ + (1/2:ℝ) • γ 1 := by
  let γ := bookActualCanonicalAxisCurvature P Ω A₀ (1/2) half_pos_mem
  let tn := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  obtain ⟨hγ,hAll,_⟩ := book_actual_canonical_signed_axis_curvature P m Ω A₀ D K
    (1/2) half_pos_mem half_pos_ne
  obtain ⟨hS,hD⟩ := book_actual_canonical_axis_curvature_smooth_closed P m Ω hΩs hΩd A₀ D K
    (1/2) half_pos_mem (1:Fin 2)
  have ht := hAll tn
  change bookActualCanonicalNativeTransportedTwoTensor tn P Ω A₀ =
    bookActualCanonicalReferenceTwoTensor P Ω A₀ - ∑ j, tn.val j • γ j at ht
  have hs : (∑ j, tn.val j • γ j) = (-1/2:ℝ) • γ 1 :=
    book_actual_marked_axis_weighted_sum (-1/2) half_neg_mem (1:Fin 2) γ
  have hSign : (-1/2:ℝ) = -(1/2:ℝ) := by norm_num
  have hNeg : (-(1/2:ℝ)) • γ (1:Fin 2) = -((1/2:ℝ) • γ 1) := neg_smul (1/2:ℝ) (γ (1:Fin 2))
  rw [hs,hSign,hNeg,sub_neg_eq_add] at ht
  exact ⟨hγ 1,hS,hD,ht⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,H) ∞ (BookPhysicalMomentQuotient μ hInv 0)] in
/-- Positive and negative nonzero samples of the same literal
rank-two physical model produce exactly the same canonical
curvature field on the actual original quotient. -/
theorem audit_rank_two_actual_opposite_axis_samples_equal
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ) :
    bookActualCanonicalAxisCurvature P Ω A₀ (-1/2) half_neg_mem =
      bookActualCanonicalAxisCurvature P Ω A₀ (1/2) half_pos_mem := by
  have hP := book_actual_canonical_signed_axis_curvature P m Ω A₀ D K (1/2) half_pos_mem half_pos_ne
  have hN := book_actual_canonical_signed_axis_curvature P m Ω A₀ D K (-1/2) half_neg_mem half_neg_ne
  exact hP.2.2 _ hN.1

end RankTwoActualCanonicalAxisAudit

#print axioms BookActualPhysicalBandHamiltonianData
#print axioms book_actual_canonical_band_layer_reduction_eq
#print axioms bookActualCanonicalBandReducedLayer
#print axioms book_actual_canonical_band_layer_transport_eq
#print axioms bookActualCanonicalAxisCurvature
#print axioms book_actual_canonical_signed_axis_curvature
#print axioms book_actual_native_two_scaled_difference_smooth_closed
#print axioms book_actual_canonical_transported_two_smooth_closed
#print axioms book_actual_canonical_axis_curvature_smooth_closed
#print axioms RankTwoActualCanonicalAxisAudit.audit_rank_two_actual_canonical_negative_axis
#print axioms RankTwoActualCanonicalAxisAudit.audit_rank_two_actual_opposite_axis_samples_equal
end Cannas.ActualBookNearbyFree

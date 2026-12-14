import CannasHarness.Chapter30ActualReferenceAffineClockTopVariation
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators

namespace ActualRankTwoTopClockVariationAudit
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
local instance bookActualRankTwoVariationProductChart :
    ChartedSpace (F × Y) (BookPhysicalMomentFibre μ hInv 0 × ↥(bookActualClockOpens Y 1)) :=
  prodChartedSpace F (BookPhysicalMomentFibre μ hInv 0) Y (↥(bookActualClockOpens Y 1))

/-- The second-coordinate positive velocity at a true negative
half-clock yields the negative second curvature (not its absolute
value or sign-reversed alternative). -/
theorem audit_rank_two_negative_half_single_pair_signed
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) :
    let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    let u : Y := fun j => if j = 1 then 1 else 0
    let γ := bookActualNativeTwoInChart (bookActualCanonicalAxisCurvature P Ω A₀ (1/2) half_pos_mem 1)
      b y.val
    HasDerivAt (fun s : ℝ =>
      bookActualCanonicalTransportedTopInChart P 1 (bookActualInsideAffineClock t u s) Ω A₀ b y.val)
      (bookActualMixedNormalizedTopExterior (fun _ : Fin 1 => -γ)) 0 := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  let u : Y := fun j => if j = 1 then 1 else 0
  let γ := bookActualNativeTwoInChart (bookActualCanonicalAxisCurvature P Ω A₀ (1/2) half_pos_mem 1)
    b y.val
  have hB : bookActualCanonicalReferenceSignedClockTangent P Ω A₀ (1/2) half_pos_mem b y.val u = -γ := by
    simp [bookActualCanonicalReferenceSignedClockTangent,Fin.sum_univ_two,
      bookActualCanonicalReferenceChartCoefficients,u,γ]
    exact neg_one_smul ℝ γ
  have h := book_actual_canonical_reference_top_affine_clock_hasDerivAt (n:=1) P m Ω A₀ D K
    (1/2) half_pos_mem half_pos_ne t u b y
  have h₁ (A : H [⋀^Fin 2]→L[ℝ] ℝ) :
      bookActualTopLineVariation (n:=1) A (-γ) =
        bookActualMixedNormalizedTopExterior (fun _ : Fin 1 => -γ) := by
    unfold bookActualTopLineVariation
    rw [Fin.sum_univ_one]
    apply congrArg bookActualMixedNormalizedTopExterior
    funext j
    exact if_pos (Subsingleton.elim j 0)
  rw [hB,h₁] at h
  exact h

/-- A non-axis direction with both original marked velocities nonzero:
the two genuine mixed four-form terms replace opposite pair slots,
with the coefficient Γ₁−Γ₀. -/
theorem audit_rank_two_negative_half_two_pair_mixed_direction
    (m : Y ≃L[ℝ] V) (Ω : BookNativeTwoForm E M)
    (A₀ : BookFixedOrbitProjection (E:=F) (F:=H) G (X:=L₀))
    (D : BookActualPhysicalBandHamiltonianData (F:=F) P m Ω)
    {α : Fin 2 → L₀ → F →L[ℝ] ℝ} {κ : Fin 2 → BookNativeTwoForm F L₀}
    (K : BookActualSignedCouplingEval P Ω (bookNativeTwoPullback (E:=F) (F:=E) i₀ Ω) α κ)
    (b : Q₀) (y : (chartAt H b).target) :
    let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
    let u : Y := fun j => if j = 0 then 1 else -1
    let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val
    let C := -B (some 0) + B (some 1)
    let A := bookActualNativeTwoInChart (bookActualCanonicalNativeTransportedTwoTensor t P Ω A₀)
      b y.val
    HasDerivAt (fun s : ℝ =>
      bookActualCanonicalTransportedTopInChart P 2 (bookActualInsideAffineClock t u s) Ω A₀ b y.val)
      (bookActualMixedNormalizedTopExterior (fun j : Fin 2 => if j=0 then C else A) +
        bookActualMixedNormalizedTopExterior (fun j : Fin 2 => if j=1 then C else A)) 0 := by
  let t := bookActualMarkedAxisClock (-1/2) half_neg_mem (1:Fin 2)
  let u : Y := fun j => if j = 0 then 1 else -1
  let B := bookActualCanonicalReferenceChartCoefficients P Ω A₀ (1/2) half_pos_mem b y.val
  have hB : bookActualCanonicalReferenceSignedClockTangent P Ω A₀ (1/2) half_pos_mem b y.val u =
      -B (some 0) + B (some 1) := by
    simp [bookActualCanonicalReferenceSignedClockTangent,Fin.sum_univ_two,u,B]
    simpa only [B,one_div] using (neg_one_smul ℝ (B (some (0:Fin 2))))
  have h := book_actual_canonical_reference_top_affine_clock_hasDerivAt (n:=2) P m Ω A₀ D K
    (1/2) half_pos_mem half_pos_ne t u b y
  rw [hB] at h
  simpa only [bookActualTopLineVariation,Fin.sum_univ_two] using h
end ActualRankTwoTopClockVariationAudit

#print axioms bookActualTopLineVariation
#print axioms book_actual_normalized_top_line_hasDerivAt
#print axioms bookActualInsideAffineClock
#print axioms book_actual_inside_affine_clock_eventually
#print axioms bookActualCanonicalReferenceSignedClockTangent
#print axioms book_actual_canonical_reference_chart_affine_line
#print axioms book_actual_canonical_reference_top_affine_clock_hasDerivAt
#print axioms ActualRankTwoTopClockVariationAudit.audit_rank_two_negative_half_single_pair_signed
#print axioms ActualRankTwoTopClockVariationAudit.audit_rank_two_negative_half_two_pair_mixed_direction

end Cannas.ActualBookNearbyFree

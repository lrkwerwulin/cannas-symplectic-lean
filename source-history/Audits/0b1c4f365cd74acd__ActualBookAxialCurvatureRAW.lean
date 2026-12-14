import CannasHarness.Chapter30ActualPhysicalAxisCurvatureDescent
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

namespace RankTwoAxisAudit
private abbrev Y := BookActualClockCoordinates (Fin 2)
private theorem ha : |(-2:ℝ)| < (3:ℝ) := by norm_num
private def t₀ : ↥(bookActualClockOpens Y 3) := bookActualMarkedAxisClock (-2) ha 0
private def t₁ : ↥(bookActualClockOpens Y 3) := bookActualMarkedAxisClock (-2) ha 1

/-- Actual distinct axes with negative sample sizes, not zero
clocks or an arbitrary finite list of labels. -/
theorem audit_two_real_signed_axis_vectors :
    (t₀:Y) 0 = -2 ∧ (t₀:Y) 1 = 0 ∧ (t₁:Y) 0 = 0 ∧ (t₁:Y) 1 = -2 ∧
      (t₀:Y) ≠ (t₁:Y) := by
  have h₀ : (t₀:Y) 0 = -2 := book_actual_marked_axis_clock_at (-2) ha 0
  have h₁ : (t₀:Y) 1 = 0 := book_actual_marked_axis_clock_off (-2) ha (by decide)
  have h₂ : (t₁:Y) 0 = 0 := book_actual_marked_axis_clock_off (-2) ha (by decide)
  have h₃ : (t₁:Y) 1 = -2 := book_actual_marked_axis_clock_at (-2) ha 1
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  intro h
  have hh := congrFun h (0 : Fin 2)
  rw [h₀,h₂] at hh
  norm_num at hh

/-- Sanity check for the division and sign: the transported
scalar value is 11, not −1, at the negative physical sample. -/
theorem audit_extract_negative_sample_sign :
    (-2:ℝ)⁻¹ • ((5:ℝ)-11) = 3 :=
  book_axis_extract_signed_coefficient (by norm_num) 5 11 3 (by norm_num [smul_eq_mul])

section ActualPhysicalAxes
variable {G M : Type*} [Group G] [TopologicalSpace M] [MulAction G M]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x) = μ x} {c : Y}

/-- Both nonzero clocks are read by the same original μ on actual
physical representatives; there is neither a replacement quotient
nor a re-centered abstract value in this test. -/
theorem audit_two_axes_in_original_moment_levels
    (P : BookActualMomentBandHomeo μ hInv c 3) (z : BookPhysicalMomentFibre μ hInv c) :
    μ (P.physical (z,t₀)).val = c + Pi.single 0 (-2:ℝ) ∧
      μ (P.physical (z,t₁)).val = c + Pi.single 1 (-2:ℝ) := by
  exact ⟨P.clock z t₀,P.clock z t₁⟩

end ActualPhysicalAxes
end RankTwoAxisAudit

#print axioms bookActualMarkedAxisClock
#print axioms book_actual_marked_axis_clock_nonzero
#print axioms book_actual_half_radius_axis_size
#print axioms book_actual_marked_axis_weighted_sum
#print axioms book_native_two_pullback_scaled_difference
#print axioms book_axis_extract_signed_coefficient
#print axioms bookActualIndividualTransportedTensor
#print axioms book_actual_individual_transported_signed_pullback
#print axioms bookActualAxialCurvature
#print axioms book_actual_axial_curvature_pullback
#print axioms book_actual_axial_curvature_unique
#print axioms book_actual_axial_curvature_independent
#print axioms book_actual_fixed_reduced_affine_from_axial_curvature
#print axioms RankTwoAxisAudit.audit_two_real_signed_axis_vectors
#print axioms RankTwoAxisAudit.audit_extract_negative_sample_sign
#print axioms RankTwoAxisAudit.audit_two_axes_in_original_moment_levels
end Cannas.ActualBookNearbyFree

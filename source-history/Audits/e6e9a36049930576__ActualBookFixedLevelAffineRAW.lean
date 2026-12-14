import CannasHarness.Chapter30ActualPhysicalFixedReducedAffine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace RankTwoAudit

private abbrev Y := Fin 2 → ℝ
private def val₂ : Y := fun j => if j = 0 then 1 else -2
private def C : Opens Y := ⟨Metric.ball 0 3,Metric.isOpen_ball⟩
private def t₂ : C := by
  have h : ‖val₂‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).2 (by
    intro j
    fin_cases j <;> norm_num [val₂,Real.norm_eq_abs])
  exact ⟨val₂,by change dist val₂ 0 < 3; rw [dist_zero_right]; exact h.trans_lt (by norm_num)⟩

/-- The physical two-clock value is (1,-2). Its constant-clock
inclusion has zero derivative in both real clock coordinates. -/
theorem audit_rank_two_actual_constant_clock_jet :
    (t₂:Y) 0 = 1 ∧ (t₂:Y) 1 = -2 ∧
    mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓘(ℝ,ℝ × ℝ).prod 𝓘(ℝ,Y))
      (fun x : ℝ × ℝ => (x,t₂)) (3,4) (5,7) = ((5,7),0) := by
  exact ⟨rfl,rfl,book_native_fixed_clock_product_mfderiv t₂ (3,4) (5,7)⟩

section Physical
variable {G E F M : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
  {μ : M → Y} {hInv : ∀ (g : G) x, μ (g • x)=μ x} {c : Y}
variable [ChartedSpace F ↥(bookMomentLevelAction μ hInv c)]

/-- Audit the numeral signs on the exact original physical slice.
This test deliberately retains the full ambient coupling equation,
not the asserted restriction. Two unequal nonzero clocks are used. -/
theorem audit_rank_two_physical_signed_restriction
    (P : BookActualMomentBandHomeo μ hInv c 3)
    (Ω : BookNativeTwoForm E M) (β : BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c))
    (α : Fin 2 → ↥(bookMomentLevelAction μ hInv c) → F →L[ℝ] ℝ) (κ : Fin 2 → BookNativeTwoForm F ↥(bookMomentLevelAction μ hInv c))
    (K : BookActualSignedCouplingEval P Ω β α κ) :
    bookNativeTwoPullback (E:=F) (F:=E) (fun z : ↥(bookMomentLevelAction μ hInv c) => (P.physical (z,t₂)).val) Ω =
      β - (κ 0 + (-2:ℝ) • κ 1) := by
  have ht := book_actual_physical_fixed_clock_signed_tensor P K t₂
  simpa only [Fin.sum_univ_two,show (t₂:Y) 0 = 1 from rfl,
    show (t₂:Y) 1 = -2 from rfl,one_smul] using ht

end Physical
end RankTwoAudit

#print axioms book_native_two_pullback_comp
#print axioms book_native_two_pullback_affine
#print axioms book_actual_fixed_orbit_local_section_at
#print axioms book_actual_fixed_orbit_projection_right_split
#print axioms book_actual_smooth_of_fixed_orbit_projection_comp
#print axioms book_actual_fixed_orbit_two_pullback_injective
#print axioms bookActualFixedOrbitDiffeomorph
#print axioms book_native_fixed_clock_product_mfderiv
#print axioms book_actual_physical_fixed_clock_signed_tensor
#print axioms book_actual_physical_forward_regular_level_smooth
#print axioms book_actual_physical_backward_regular_level_smooth
#print axioms book_actual_physical_reduced_same_homeomorph
#print axioms book_actual_physical_reduced_ambient_pullback
#print axioms book_actual_physical_reduced_signed_pullback
#print axioms book_actual_physical_reduced_signed_affine
#print axioms RankTwoAudit.audit_rank_two_actual_constant_clock_jet
#print axioms RankTwoAudit.audit_rank_two_physical_signed_restriction
end Cannas.ActualBookNearbyFree

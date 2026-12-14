import CannasHarness.Chapter17ActualKodairaThurstonChartwiseGlobalDifferential
import CannasHarness.Chapter17ActualKodairaThurstonRealDeckCharacterSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! The actual period map into the real deck characters is additive and
real-linear. The linearity proof uses genuine derivatives of sums and
scalings of actual lifted primitives, not an assumed linear integration. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold

namespace CannasHarness.Ch17ActualKodairaThurston

theorem ktActualOneFormCoverLift_add (α β : KTNativeOneForm) (z : Phase) :
    ktActualOneFormCoverLift (α + β) z =
      ktActualOneFormCoverLift α z + ktActualOneFormCoverLift β z := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ktActualOneFormCoverLift]

theorem ktActualOneFormCoverLift_smul (a : ℝ) (α : KTNativeOneForm) (z : Phase) :
    ktActualOneFormCoverLift (a • α) z = a • ktActualOneFormCoverLift α z := by
  apply ContinuousLinearMap.ext
  intro u
  simp [ktActualOneFormCoverLift]

def ktClosedChartwiseDeckCharacter (α : KTClosedChartwiseOneForm) : KTRealDeckCharacter := by
  let c := ktActualOneFormDeckCharacter α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)
  exact ⟨fun γ => (c γ).toAdd,fun γ η => congrArg Multiplicative.toAdd (c.map_mul γ η)⟩

theorem ktDeckPeriod_eq_difference_of_any_lifted_primitive (α : KTClosedChartwiseOneForm)
    (G : Phase → ℝ) (hG : ∀ z, HasFDerivAt G (ktActualOneFormCoverLift α.1 z) z)
    (γ : PrintedGamma) (z : Phase) :
    (ktClosedChartwiseDeckCharacter α).1 γ = G (γ • z) - G z := by
  let F := ktClosedCoverRadialPrimitive α.1
  let D : Phase → ℝ := F - G
  have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
    (ktClosedChartwiseOneForm_closed α)).2
  have hD (t : Phase) : HasFDerivAt D (0 : Phase →L[ℝ] ℝ) t := by
    simpa only [sub_self] using (hF t).sub (hG t)
  have h := is_const_of_fderiv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).fderiv) (γ • z) z
  change F (γ • z) - G (γ • z) = F z - G z at h
  have hC : (ktClosedChartwiseDeckCharacter α).1 γ = F (γ • z) - F z :=
    ktActualOneFormDeckCharacter_value_at α.1 (ktClosedChartwiseOneForm_smooth α)
      (ktClosedChartwiseOneForm_closed α) γ z
  linarith only [h,hC]

def ktClosedChartwisePeriodLinear : KTClosedChartwiseOneForm →ₗ[ℝ] KTRealDeckCharacter where
  toFun := ktClosedChartwiseDeckCharacter
  map_add' α β := by
    apply Subtype.ext
    funext γ
    let F := ktClosedCoverRadialPrimitive α.1
    let G := ktClosedCoverRadialPrimitive β.1
    have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
      (ktClosedChartwiseOneForm_closed α)).2
    have hG := (ktActualOneFormCoverLift_primitive β.1 (ktClosedChartwiseOneForm_smooth β)
      (ktClosedChartwiseOneForm_closed β)).2
    have hFG (t : Phase) :
        HasFDerivAt (F + G) (ktActualOneFormCoverLift (α + β).1 t) t := by
      change HasFDerivAt (F + G) (ktActualOneFormCoverLift (α.1 + β.1) t) t
      rw [ktActualOneFormCoverLift_add]
      exact (hF t).add (hG t)
    change (ktClosedChartwiseDeckCharacter (α + β)).1 γ =
      (ktClosedChartwiseDeckCharacter α).1 γ + (ktClosedChartwiseDeckCharacter β).1 γ
    rw [ktDeckPeriod_eq_difference_of_any_lifted_primitive (α + β) (F+G) hFG γ 0,
      ktDeckPeriod_eq_difference_of_any_lifted_primitive α F hF γ 0,
      ktDeckPeriod_eq_difference_of_any_lifted_primitive β G hG γ 0]
    change F (γ • (0 : Phase)) + G (γ • (0 : Phase)) - (F 0 + G 0) =
      (F (γ • (0 : Phase)) - F 0) + (G (γ • (0 : Phase)) - G 0)
    ring
  map_smul' a α := by
    apply Subtype.ext
    funext γ
    let F := ktClosedCoverRadialPrimitive α.1
    have hF := (ktActualOneFormCoverLift_primitive α.1 (ktClosedChartwiseOneForm_smooth α)
      (ktClosedChartwiseOneForm_closed α)).2
    have hA (t : Phase) :
        HasFDerivAt (a • F) (ktActualOneFormCoverLift (a • α).1 t) t := by
      change HasFDerivAt (a • F) (ktActualOneFormCoverLift (a • α.1) t) t
      rw [ktActualOneFormCoverLift_smul]
      exact (hF t).const_smul a
    change (ktClosedChartwiseDeckCharacter (a • α)).1 γ =
      a • (ktClosedChartwiseDeckCharacter α).1 γ
    rw [ktDeckPeriod_eq_difference_of_any_lifted_primitive (a • α) (a • F) hA γ 0,
      ktDeckPeriod_eq_difference_of_any_lifted_primitive α F hF γ 0]
    change a • F (γ • (0 : Phase)) - a • F 0 = a • (F (γ • (0 : Phase)) - F 0)
    rw [smul_sub]

/-- An actual primitive on the original atlas pulls back to an actual
primitive of the verified covector upstairs. -/
theorem ktActualChartwisePrimitive_pullback (f : ActualKTQuotient → ℝ) (α : KTNativeOneForm)
    (h : KTAtlasIsPrimitive f α) (z : Phase) :
    HasFDerivAt (f ∘ ktProjection) (ktActualOneFormCoverLift α z) z := by
  have hw := ktComplexCoordinate_mem_chartTarget (ktLocalCube_self z)
  have hf := h z (ktComplexCoordinates z) hw
  have hn : (ω : ℕ∞ω) ≠ 0 := by decide
  have hκ := ((ktComplexCoordinates_realContDiff ω).differentiable hn z).hasFDerivAt
  have hd := hf.1.hasFDerivAt.comp z hκ
  rw [hf.2,← ktActualOneFormCoverLift_local α z z (ktLocalCube_self z)] at hd
  have he : (f ∘ (ktComplexChart z).symm) ∘ ktComplexCoordinates = f ∘ ktProjection :=
    funext fun t => congrArg f (ktRealChart_of_cover_projection z t)
  rwa [he] at hd

theorem ktClosedChartwisePeriod_zero_of_exact (α : KTClosedChartwiseOneForm)
    (h : α ∈ ktChartwiseExactSubmodule) : ktClosedChartwisePeriodLinear α = 0 := by
  obtain ⟨f,_,hp⟩ := (ktChartwiseExact_mem_iff_global_smooth_primitive α).mp h
  apply Subtype.ext
  funext γ
  change (ktClosedChartwiseDeckCharacter α).1 γ = 0
  rw [ktDeckPeriod_eq_difference_of_any_lifted_primitive α (f ∘ ktProjection)
    (ktActualChartwisePrimitive_pullback f α.1 hp) γ 0]
  change f (ktProjection (γ • (0 : Phase))) - f (ktProjection (0 : Phase)) = 0
  rw [ktProjection_smul,sub_self]

def ktClosedCoordinateOneForm (w : KTFormWeights) : KTClosedChartwiseOneForm :=
  ⟨ktActualCoordinateForm w,ktActualCoordinateForm_smooth w,ktActualCoordinateForm_closed w⟩

theorem ktActualCoordinateOneFormCoverLift (w : KTFormWeights) (z : Phase) :
    ktActualOneFormCoverLift (ktActualCoordinateForm w) z = ktRealCoordinateCovector w := by
  have he := ktActualCoverChartForm_pullback w z
  rw [(ktOriginalChartProjection_eventually z).fderiv_eq] at he
  exact (ktActualOneFormCoverLift_local (ktActualCoordinateForm w) z z (ktLocalCube_self z)).trans he

theorem ktClosedChartwisePeriod_coordinate (w : KTFormWeights) :
    ktClosedChartwisePeriodLinear (ktClosedCoordinateOneForm w) = ktDeckCharacterFromWeights w := by
  apply Subtype.ext
  funext γ
  let L := ktRealCoordinateCovector w
  have hL (z : Phase) :
      HasFDerivAt L (ktActualOneFormCoverLift (ktClosedCoordinateOneForm w).1 z) z := by
    change HasFDerivAt L (ktActualOneFormCoverLift (ktActualCoordinateForm w) z) z
    rw [ktActualCoordinateOneFormCoverLift]
    exact L.hasFDerivAt
  change (ktClosedChartwiseDeckCharacter (ktClosedCoordinateOneForm w)).1 γ =
    ktFormPairing w (ktIntegralTripleCast (deckReadout γ).toAdd)
  rw [ktDeckPeriod_eq_difference_of_any_lifted_primitive (ktClosedCoordinateOneForm w) L hL γ 0]
  have he := ktCoordinateCovector_deck_difference w (0 : Phase) γ
  rw [map_sub] at he
  exact he

#print axioms ktDeckPeriod_eq_difference_of_any_lifted_primitive
#print axioms ktClosedChartwisePeriodLinear
#print axioms ktActualChartwisePrimitive_pullback
#print axioms ktClosedChartwisePeriod_zero_of_exact
#print axioms ktClosedChartwisePeriod_coordinate

end CannasHarness.Ch17ActualKodairaThurston

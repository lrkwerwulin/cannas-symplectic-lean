import CannasHarness.Chapter24ActualSO3SmoothKks
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! The exact ordinary exterior-derivative expression for the actual
KKS chart form vanishes on the true two-dimensional model. This uses
the resident stock alternatized Fréchet derivative operator; no cached
convenience `extDeriv` wrapper or abstract closedness theorem is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter24ActualSO3KksChartClosed
open Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3CoadjointRotatedAtlas
  Chapter24ActualSO3SmoothKks

theorem actualKksPlane_alternating_three_zero (x : Position) (hx : x ≠ 0)
    (η : OrthogonalPlane x [⋀^Fin 3]→L[ℝ] ℝ) : η = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hdep : ¬ LinearIndependent ℝ v := by
    intro h
    have hdim := h.fintype_card_le_finrank
    rw [actualKksModel_finrank_two x hx] at hdim
    norm_num at hdim
  exact η.toAlternatingMap.map_linearDependent v hdep

/-- Fréchet derivative followed by the literal stock alternatization,
i.e. the fully unfolded Mathlib ordinary exterior derivative of the
genuine smooth chart pullback. This is not an arbitrary 3-form standing
in for that derivative. -/
theorem actualOrbitKks_chart_exterior_derivative_zero {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (actualOrbitChartKksPullback A g) u) = 0 :=
  actualKksPlane_alternating_three_zero x hx _

theorem actualOrbitKks_chart_exterior_derivative_within_agrees_and_zero
    {x : Position} {hx : x ≠ 0} (A : NativeSO3CoadjointSpherePatch x hx) (g : G)
    (u : OrthogonalPlane x) (hu : u ∈ (rotatedNativeOrbitChart A g).target) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (actualOrbitChartKksPullback A g) (rotatedNativeOrbitChart A g).target u) =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (actualOrbitChartKksPullback A g) u) ∧
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderivWithin ℝ (actualOrbitChartKksPullback A g) (rotatedNativeOrbitChart A g).target u) = 0 := by
  rw [fderivWithin_of_isOpen (rotatedNativeOrbitChart A g).open_target hu]
  exact ⟨rfl,actualOrbitKks_chart_exterior_derivative_zero A g u⟩

#print axioms actualKksPlane_alternating_three_zero
#print axioms actualOrbitKks_chart_exterior_derivative_zero
#print axioms actualOrbitKks_chart_exterior_derivative_within_agrees_and_zero
end CannasHarness.Chapter24ActualSO3KksChartClosed

import CannasHarness.Chapter28RegularChartOverlap
import CannasHarness.Chapter28MomentProductRestriction

/-!
# Actual regular-chart transition rigidity

The overlap and group-valued translation are constructed from the original
charts. The original two-form forces the exact alternating Maurer correction;
for two normalized charts its logarithmic differential is symmetric. This is
NOT a claimed global Lie-algebra logarithm or global gluing theorem.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularTransitionRigidity
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Chapter28MomentGaugeLaw
open CannasHarness.Chapter28RegularChartOverlap
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p q : M}
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IM" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
private theorem pullback_eq_of_eventuallyEq (w : SymplecticForm E M)
    {f g : (D →L[ℝ] ℝ) → M} {ξ : D →L[ℝ] ℝ} (he : f =ᶠ[nhds ξ] g)
    (α β : D →L[ℝ] ℝ) :
    Form.eval₂ (Form.pullback f w.form) ξ α β = Form.eval₂ (Form.pullback g w.form) ξ α β := by
  have hv := he.eq_of_nhds
  have hd := he.mfderiv_eq (I := IB) (I' := IM)
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (f ξ)).compContinuousLinearMap
    (show (D →L[ℝ] ℝ) →L[ℝ] E from mfderiv IB IM f ξ)) ![α,β] =
    ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (g ξ)).compContinuousLinearMap
    (show (D →L[ℝ] ℝ) →L[ℝ] E from mfderiv IB IM g ξ)) ![α,β]
  rw [hv,hd]

/-- Exact correction determined by the ORIGINAL native two-form on the
ACTUAL open overlap. No assumption about old chart centers in this overlap. -/
theorem transitionGauge_base_correction
    (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) (α β : D →L[ℝ] ℝ) :
    Form.eval₂ (baseTwoForm C₁ w) ξ α β =
      β (gaugeLog (transitionGauge C₁ C₂) ξ α) -
      α (gaugeLog (transitionGauge C₁ C₂) ξ β) + Form.eval₂ (baseTwoForm C₂ w) ξ α β := by
  let W := overlapBase C₁ C₂
  let h := transitionGauge C₁ C₂
  have h₂ : ξ ∈ C₂.U := overlapBase_subset_right C₁ C₂ hξ
  let C := recenter C₂ ξ h₂
  have hp : μ (momentSection C₂ ξ) ∈ W := by
    rw [section_moment C₂ h₂]
    exact hξ
  let R := restrictBase C W (overlapBase_isOpen C₁ C₂) (overlapBase_subset_right C₁ C₂) hp
  have hh : ContMDiffOn IB 𝓘(ℝ,D) ∞ h R.U := transitionGauge_smooth C₁ C₂
  have H := gaugeSection_pullback R w hm hsym h hh hξ α β
  change Form.eval₂ (Form.pullback (gaugeSection C₂ h) w.form) ξ α β =
    β (gaugeLog h ξ α) - α (gaugeLog h ξ β) + Form.eval₂ (baseTwoForm C₂ w) ξ α β at H
  have he : gaugeSection C₂ h =ᶠ[nhds ξ] momentSection C₁ :=
    Filter.eventuallyEq_of_mem ((overlapBase_isOpen C₁ C₂).mem_nhds hξ)
      (fun η hη ↦ section_as_transitionGauge C₁ C₂ hη)
  have He := pullback_eq_of_eventuallyEq w he α β
  exact He.symm.trans H

/-- Rigidity of ACTUAL transitions between normalized original moment
charts. This is an equality of native Maurer logarithmic differentials,
not a supplied closedness condition or an assumed Lie-algebra lift. -/
theorem normalized_transitionGauge_log_symmetric
    (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (hz₁ : ∀ ξ ∈ C₁.U, ∀ α β : D →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₁ w) ξ α β = 0)
    (hz₂ : ∀ ξ ∈ C₂.U, ∀ α β : D →L[ℝ] ℝ, Form.eval₂ (baseTwoForm C₂ w) ξ α β = 0)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) (α β : D →L[ℝ] ℝ) :
    β (gaugeLog (transitionGauge C₁ C₂) ξ α) = α (gaugeLog (transitionGauge C₁ C₂) ξ β) := by
  have H := transitionGauge_base_correction C₁ C₂ w hm hsym hξ α β
  rw [hz₁ ξ hξ.1 α β,hz₂ ξ (overlapBase_subset_right C₁ C₂ hξ) α β,add_zero] at H
  linarith

end CannasHarness.Chapter28RegularTransitionRigidity

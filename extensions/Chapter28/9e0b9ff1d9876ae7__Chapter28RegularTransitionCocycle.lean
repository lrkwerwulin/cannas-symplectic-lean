import CannasHarness.Chapter28RegularTransitionRigidity

/-! Exact inverse and triple-overlap identities for the ACTUAL transitions.
These local identities do not assert global gluing or a global logarithm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularTransitionCocycle
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28RegularChartOverlap
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p q r : M}
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))

/-- The overlap is EXACTLY the original moment image of the actual
intersection, not an unjustified intersection of full inverse images. -/
theorem overlapBase_eq_moment_image (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    overlapBase C₁ C₂ = μ '' (C₁.product.target ∩ C₂.product.target) := by
  ext ξ
  constructor
  · intro hξ
    exact ⟨momentSection C₁ ξ,⟨section_mem_region C₁ hξ.1,hξ.2⟩,section_moment C₁ hξ.1⟩
  · rintro ⟨x,⟨hx₁,hx₂⟩,rfl⟩
    have hy : C₁.product.symm x ∈ (chartTransition C₁ C₂).source := by
      change C₁.product.symm x ∈ C₁.product.source ∩ C₁.product ⁻¹' C₂.product.target
      refine ⟨C₁.product.map_target hx₁,?_⟩
      change C₁.product (C₁.product.symm x) ∈ C₂.product.target
      rw [C₁.product.right_inv hx₁]
      exact hx₂
    rw [chartTransition_source] at hy
    have H := hy.2
    rwa [inverse_base_eq_moment C₁ hx₁] at H

theorem chartTransition_smooth (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    ContMDiffOn IP IP ∞ (chartTransition C₁ C₂) (chartTransition C₁ C₂).source :=
  C₂.inverse_smooth.comp (C₁.smooth.mono (fun _ hz ↦ hz.1)) (fun _ hz ↦ hz.2)

theorem chartTransition_inverse_smooth (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    ContMDiffOn IP IP ∞ (chartTransition C₁ C₂).symm (chartTransition C₁ C₂).target :=
  chartTransition_smooth C₂ C₁

/-- The reverse ACTUAL gauge is the pointwise group inverse on its exact
open overlap. -/
theorem transitionGauge_inverse (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) :
    transitionGauge C₂ C₁ ξ = (transitionGauge C₁ C₂ ξ)⁻¹ := by
  have hswap : ξ ∈ overlapBase C₂ C₁ := overlapBase_symm C₁ C₂ ▸ hξ
  have hs : (1,ξ) ∈ (chartTransition C₁ C₂).source := by
    rw [chartTransition_source]
    exact ⟨mem_univ _,hξ⟩
  have H := (chartTransition C₁ C₂).left_inv hs
  change chartTransition C₂ C₁ (chartTransition C₁ C₂ (1,ξ)) = (1,ξ) at H
  rw [chartTransition_apply C₁ C₂ 1 hξ,one_mul,chartTransition_apply C₂ C₁ _ hswap] at H
  have H₁ : transitionGauge C₁ C₂ ξ * transitionGauge C₂ C₁ ξ = 1 := congrArg Prod.fst H
  apply mul_left_cancel (a := transitionGauge C₁ C₂ ξ)
  exact H₁.trans (mul_inv_cancel _).symm

/-- Pairwise actual overlaps give the actual first/third overlap. -/
theorem overlapBase_trans (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) (C₃ : EquivariantMomentProduct ψ μ r)
    {ξ : D →L[ℝ] ℝ} (h₁₂ : ξ ∈ overlapBase C₁ C₂) (h₂₃ : ξ ∈ overlapBase C₂ C₃) :
    ξ ∈ overlapBase C₁ C₃ := by
  have hs : momentSection C₁ ξ = ψ.action (transitionGauge C₁ C₂ ξ) (momentSection C₂ ξ) :=
    (section_as_transitionGauge C₁ C₂ h₁₂).symm.trans (C₂.equivariant _ _ h₂₃.1)
  refine ⟨h₁₂.1,?_⟩
  change momentSection C₁ ξ ∈ C₃.product.target
  rw [hs]
  exact C₃.saturated _ _ h₂₃.2

/-- The ACTUAL transition gauges satisfy the exact multiplicative cocycle
identity on actual triple overlaps. No cocycle or global lift is assumed. -/
theorem transitionGauge_cocycle (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) (C₃ : EquivariantMomentProduct ψ μ r)
    {ξ : D →L[ℝ] ℝ} (h₁₂ : ξ ∈ overlapBase C₁ C₂) (h₂₃ : ξ ∈ overlapBase C₂ C₃) :
    transitionGauge C₁ C₃ ξ = transitionGauge C₁ C₂ ξ * transitionGauge C₂ C₃ ξ := by
  have hs : momentSection C₁ ξ = ψ.action (transitionGauge C₁ C₂ ξ) (momentSection C₂ ξ) :=
    (section_as_transitionGauge C₁ C₂ h₁₂).symm.trans (C₂.equivariant _ _ h₂₃.1)
  have H : C₃.product.symm (momentSection C₁ ξ) =
      (transitionGauge C₁ C₂ ξ * transitionGauge C₂ C₃ ξ,ξ) := by
    rw [hs,inverse_action C₃ _ h₂₃.2,transition_inverse_pair C₂ C₃ h₂₃]
  exact congrArg Prod.fst H

end CannasHarness.Chapter28RegularTransitionCocycle

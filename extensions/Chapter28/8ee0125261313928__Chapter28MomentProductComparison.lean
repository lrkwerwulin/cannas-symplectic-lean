import CannasHarness.Chapter28CircleProductNormalizedMoment

/-! Actual comparison between TWO original manifolds, not an assumed
comparison map. Equal base domains give the exact whole saturated targets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentProductComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
variable {D G E F M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
variable {ψ₁ : SmoothAction D G E M} {μ₁ : M → D →L[ℝ] ℝ} {p₁ : M}
  {ψ₂ : SmoothAction D G F N} {μ₂ : N → D →L[ℝ] ℝ} {p₂ : N}
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Actual inverse of the first original chart followed by the second. -/
def momentComparison (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) : OpenPartialHomeomorph M N :=
  C₁.product.symm.trans C₂.product

theorem momentComparison_source (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (hU : C₁.U = C₂.U) :
    (momentComparison C₁ C₂).source = C₁.product.target := by
  ext x
  constructor
  · intro hx; exact hx.1
  · intro hx
    refine ⟨hx,?_⟩
    rw [C₂.source_eq,← hU]
    exact C₁.source_eq ▸ C₁.product.map_target hx

theorem momentComparison_target (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (hU : C₁.U = C₂.U) :
    (momentComparison C₁ C₂).target = C₂.product.target := by
  ext x
  constructor
  · intro hx; exact hx.1
  · intro hx
    refine ⟨hx,?_⟩
    change C₂.product.symm x ∈ C₁.product.source
    rw [C₁.source_eq,hU]
    exact C₂.source_eq ▸ C₂.product.map_target hx

theorem momentComparison_smooth (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) :
    ContMDiffOn IM IN ∞ (momentComparison C₁ C₂) (momentComparison C₁ C₂).source :=
  C₂.smooth.comp (C₁.inverse_smooth.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)

theorem momentComparison_inverse_smooth (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) :
    ContMDiffOn IN IM ∞ (momentComparison C₁ C₂).symm (momentComparison C₁ C₂).target :=
  C₁.smooth.comp (C₂.inverse_smooth.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)

/-- Original moments are literally preserved on the actual source. -/
theorem momentComparison_moment (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) {x : M}
    (hx : x ∈ (momentComparison C₁ C₂).source) :
    μ₂ (momentComparison C₁ C₂ x) = μ₁ x := by
  have hξ : (C₁.product.symm x).2 ∈ C₂.U := (C₂.source_eq ▸ hx.2).2
  change μ₂ (C₂.product (C₁.product.symm x)) = μ₁ x
  exact (C₂.moment _ _ hξ).trans (inverse_base_eq_moment C₁ hx.1)

/-- Equivariance is for the two ORIGINAL actions on their manifolds. -/
theorem momentComparison_equivariant (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (g : G) {x : M}
    (hx : x ∈ (momentComparison C₁ C₂).source) :
    momentComparison C₁ C₂ (ψ₁.action g x) = ψ₂.action g (momentComparison C₁ C₂ x) := by
  have hξ : (C₁.product.symm x).2 ∈ C₂.U := (C₂.source_eq ▸ hx.2).2
  change C₂.product (C₁.product.symm (ψ₁.action g x)) = ψ₂.action g (C₂.product (C₁.product.symm x))
  rw [inverse_action C₁ g hx.1]
  calc
    C₂.product (g*(C₁.product.symm x).1,(C₁.product.symm x).2) =
        ψ₂.action (g*(C₁.product.symm x).1) (C₂.product (1,(C₁.product.symm x).2)) := C₂.equivariant _ _ hξ
    _ = ψ₂.action g (ψ₂.action (C₁.product.symm x).1 (C₂.product (1,(C₁.product.symm x).2))) := ψ₂.mul _ _ _
    _ = ψ₂.action g (C₂.product (C₁.product.symm x)) :=
      congrArg (ψ₂.action g) (C₂.equivariant _ _ hξ).symm

theorem momentComparison_source_saturated (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (hU : C₁.U = C₂.U) (g : G) {x : M}
    (hx : x ∈ (momentComparison C₁ C₂).source) :
    ψ₁.action g x ∈ (momentComparison C₁ C₂).source := by
  rw [momentComparison_source C₁ C₂ hU] at hx ⊢
  exact C₁.saturated g x hx

theorem momentComparison_target_saturated (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (hU : C₁.U = C₂.U) (g : G) {x : N}
    (hx : x ∈ (momentComparison C₁ C₂).target) :
    ψ₂.action g x ∈ (momentComparison C₁ C₂).target := by
  rw [momentComparison_target C₁ C₂ hU] at hx ⊢
  exact C₂.saturated g x hx

/-- Equal original central moment values fix the selected original points. -/
theorem momentComparison_center (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁)
    (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂) (hc : μ₁ p₁ = μ₂ p₂) :
    momentComparison C₁ C₂ p₁ = p₂ := by
  have hinv : C₁.product.symm p₁ = (1,μ₁ p₁) := by
    have hsrc : (1,μ₁ p₁) ∈ C₁.product.source := by
      rw [C₁.source_eq]
      exact ⟨mem_univ _,C₁.base_center⟩
    have H := C₁.product.left_inv hsrc
    rw [C₁.center] at H
    exact H
  change C₂.product (C₁.product.symm p₁) = p₂
  rw [hinv,hc]
  exact C₂.center

end CannasHarness.Chapter28MomentProductComparison

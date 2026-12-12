import CannasHarness.Chapter28MomentGaugeLaw

/-! ACTUAL overlap and transition gauge of two actual moment charts in
one original manifold. No transition function or overlap is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28RegularChartOverlap
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentGaugeLaw
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p q : M}
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IG" => 𝓘(ℝ,D)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))

/-- Actual open base over the intersection of the two saturated regions. -/
def overlapBase (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q) :
    Set (D →L[ℝ] ℝ) := C₁.U ∩ (momentSection C₁) ⁻¹' C₂.product.target

theorem overlapBase_isOpen (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q) :
    IsOpen (overlapBase C₁ C₂) :=
  (momentSection_contMDiffOn C₁).continuousOn.isOpen_inter_preimage C₁.base_open C₂.product.open_target

/-- The gauge is the ACTUAL inverse-chart group coordinate of the first section. -/
def transitionGauge (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q)
    (ξ : D →L[ℝ] ℝ) : G := (C₂.product.symm (momentSection C₁ ξ)).1

theorem overlapBase_subset_right (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) : overlapBase C₁ C₂ ⊆ C₂.U := by
  intro ξ hξ
  have H := (C₂.source_eq ▸ C₂.product.map_target hξ.2).2
  rw [(inverse_base_eq_moment C₂ hξ.2).trans (section_moment C₁ hξ.1)] at H
  exact H

theorem transition_inverse_pair (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) :
    C₂.product.symm (momentSection C₁ ξ) = (transitionGauge C₁ C₂ ξ,ξ) := by
  apply Prod.ext
  · rfl
  · exact (inverse_base_eq_moment C₂ hξ.2).trans (section_moment C₁ hξ.1)

/-- Equality is between the two actual original-manifold sections. -/
theorem section_as_transitionGauge (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) :
    gaugeSection C₂ (transitionGauge C₁ C₂) ξ = momentSection C₁ ξ := by
  change C₂.product (transitionGauge C₁ C₂ ξ,ξ) = momentSection C₁ ξ
  exact (congrArg C₂.product (transition_inverse_pair C₁ C₂ hξ).symm).trans (C₂.product.right_inv hξ.2)

theorem transitionGauge_smooth (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    ContMDiffOn IB IG ∞ (transitionGauge C₁ C₂) (overlapBase C₁ C₂) := by
  have H : ContMDiffOn IB IP ∞ (C₂.product.symm ∘ momentSection C₁) (overlapBase C₁ C₂) :=
    C₂.inverse_smooth.comp ((momentSection_contMDiffOn C₁).mono (fun _ hξ ↦ hξ.1)) (fun _ hξ ↦ hξ.2)
  exact contMDiff_fst.comp_contMDiffOn H

/-- Actual coordinate transition, not a separately prescribed translation. -/
def chartTransition (C₁ : EquivariantMomentProduct ψ μ p) (C₂ : EquivariantMomentProduct ψ μ q) :
    OpenPartialHomeomorph (G × (D →L[ℝ] ℝ)) (G × (D →L[ℝ] ℝ)) := C₁.product.trans C₂.product.symm

theorem chartTransition_apply (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) (g : G) {ξ : D →L[ℝ] ℝ}
    (hξ : ξ ∈ overlapBase C₁ C₂) :
    chartTransition C₁ C₂ (g,ξ) = (g*transitionGauge C₁ C₂ ξ,ξ) := by
  change C₂.product.symm (C₁.product (g,ξ)) = _
  rw [C₁.equivariant g ξ hξ.1]
  change C₂.product.symm (ψ.action g (momentSection C₁ ξ)) = _
  rw [inverse_action C₂ g hξ.2,transition_inverse_pair C₁ C₂ hξ]

theorem chartTransition_source (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    (chartTransition C₁ C₂).source = univ ×ˢ overlapBase C₁ C₂ := by
  change (C₁.product.source ∩ C₁.product ⁻¹' C₂.product.target) = _
  ext z
  constructor
  · intro hz
    have hξ : z.2 ∈ C₁.U := (C₁.source_eq ▸ hz.1).2
    refine ⟨mem_univ _,hξ,?_⟩
    have H := C₂.saturated z.1⁻¹ (C₁.product z) hz.2
    change ψ.action z.1⁻¹ (C₁.product (z.1,z.2)) ∈ C₂.product.target at H
    rw [C₁.equivariant z.1 z.2 hξ,← ψ.mul,inv_mul_cancel,ψ.one] at H
    exact H
  · intro hz
    refine ⟨C₁.source_eq.symm ▸ ⟨mem_univ _,hz.2.1⟩,?_⟩
    change C₁.product (z.1,z.2) ∈ C₂.product.target
    rw [C₁.equivariant z.1 z.2 hz.2.1]
    exact C₂.saturated z.1 _ hz.2.2

private theorem overlapBase_mem_swap (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ overlapBase C₁ C₂) :
    ξ ∈ overlapBase C₂ C₁ := by
  have h₂ := overlapBase_subset_right C₁ C₂ hξ
  refine ⟨h₂,?_⟩
  have H := C₁.saturated (transitionGauge C₁ C₂ ξ)⁻¹ (momentSection C₁ ξ) (section_mem_region C₁ hξ.1)
  rw [← section_as_transitionGauge C₁ C₂ hξ] at H
  change ψ.action (transitionGauge C₁ C₂ ξ)⁻¹ (C₂.product (transitionGauge C₁ C₂ ξ,ξ)) ∈ C₁.product.target at H
  rw [C₂.equivariant _ _ h₂,← ψ.mul,inv_mul_cancel,ψ.one] at H
  exact H

theorem overlapBase_symm (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) : overlapBase C₁ C₂ = overlapBase C₂ C₁ :=
  Set.Subset.antisymm (fun _ hξ ↦ overlapBase_mem_swap C₁ C₂ hξ) (fun _ hξ ↦ overlapBase_mem_swap C₂ C₁ hξ)

theorem chartTransition_target (C₁ : EquivariantMomentProduct ψ μ p)
    (C₂ : EquivariantMomentProduct ψ μ q) :
    (chartTransition C₁ C₂).target = univ ×ˢ overlapBase C₁ C₂ := by
  change (chartTransition C₂ C₁).source = _
  rw [chartTransition_source,overlapBase_symm C₂ C₁]

/-- Recenter the SAME actual chart at one of its actual section points.
This permits a bounded restriction about any overlap point without an
unjustified assumption that the old chart center lies in the overlap. -/
def recenter (C : EquivariantMomentProduct ψ μ p) (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ C.U) :
    EquivariantMomentProduct ψ μ (momentSection C ξ) := by
  refine ⟨C.U,C.base_open,?_,C.product,C.source_eq,?_,C.equivariant,C.moment,C.saturated,C.smooth,C.inverse_smooth⟩
  · rw [section_moment C hξ]
    exact hξ
  · rw [section_moment C hξ]
    rfl

end CannasHarness.Chapter28RegularChartOverlap

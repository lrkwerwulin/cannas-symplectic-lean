import CannasHarness.Chapter28EquivariantMomentProduct

/-!
# Genuine moment section, image and fibers in the actual local region

These are consequences of the newly constructed general equivariant moment
product, not assumptions about a pre-existing principal bundle. The fiber
is intersected with its actual saturated open target; no claim is made that
this is the full global inverse image of the displayed moment neighborhood.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}

/-- This section takes values in the ORIGINAL manifold. -/
def momentSection (C : EquivariantMomentProduct ψ μ p) (ξ : D →L[ℝ] ℝ) : M :=
  C.product (1,ξ)

theorem section_moment (C : EquivariantMomentProduct ψ μ p) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    μ (momentSection C ξ) = ξ := C.moment 1 ξ hξ

theorem section_mem_region (C : EquivariantMomentProduct ψ μ p) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    momentSection C ξ ∈ C.product.target := by
  apply C.product.map_source
  rw [C.source_eq]
  exact ⟨mem_univ _,hξ⟩

theorem region_contains_original_point (C : EquivariantMomentProduct ψ μ p) : p ∈ C.product.target := by
  have h := section_mem_region C C.base_center
  change C.product (1,μ p) ∈ C.product.target at h
  rwa [C.center] at h

theorem momentSection_contMDiffOn (C : EquivariantMomentProduct ψ μ p) :
    ContMDiffOn 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,E) ∞ (momentSection C) C.U := by
  apply C.smooth.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
  intro ξ hξ
  rw [C.source_eq]
  exact ⟨mem_univ _,hξ⟩

/-- The inverse chart's ACTUAL base coordinate is the original moment. -/
theorem inverse_base_eq_moment (C : EquivariantMomentProduct ψ μ p) {x : M}
    (hx : x ∈ C.product.target) : (C.product.symm x).2 = μ x := by
  have hy := C.product.map_target hx
  have hξ : (C.product.symm x).2 ∈ C.U := (C.source_eq ▸ hy).2
  have hh := C.moment (C.product.symm x).1 (C.product.symm x).2 hξ
  rw [C.product.right_inv hx] at hh
  exact hh.symm

/-- Literal equality of a local original moment fiber and an actual G-orbit. -/
theorem moment_fiber_in_region_eq_orbit (C : EquivariantMomentProduct ψ μ p)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    μ ⁻¹' {ξ} ∩ C.product.target = ψ.orbit (momentSection C ξ) := by
  ext x
  constructor
  · rintro ⟨hμ,hx⟩
    have hm : μ x = ξ := hμ
    have hbase : (C.product.symm x).2 = ξ := (inverse_base_eq_moment C hx).trans hm
    refine ⟨(C.product.symm x).1,?_⟩
    have H := C.equivariant (C.product.symm x).1 ξ hξ
    have he : C.product ((C.product.symm x).1,ξ) = x := by
      rw [← hbase]
      exact C.product.right_inv hx
    exact H.symm.trans he
  · rintro ⟨g,rfl⟩
    change ψ.action g (C.product (1,ξ)) ∈ μ ⁻¹' {ξ} ∩ C.product.target
    rw [← C.equivariant g ξ hξ]
    exact ⟨C.moment g ξ hξ,C.product.map_source (C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩)⟩

/-- The actual open region maps onto EXACTLY the ordinary open covector set. -/
theorem moment_image_region (C : EquivariantMomentProduct ψ μ p) :
    μ '' C.product.target = C.U := by
  ext ξ
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hy := C.product.map_target hx
    have hξ : (C.product.symm x).2 ∈ C.U := (C.source_eq ▸ hy).2
    rwa [inverse_base_eq_moment C hx] at hξ
  · intro hξ
    exact ⟨momentSection C ξ,section_mem_region C hξ,section_moment C hξ⟩

/-- Actual inverse group coordinate transforms by LEFT multiplication. -/
theorem inverse_action (C : EquivariantMomentProduct ψ μ p) (g : G) {x : M}
    (hx : x ∈ C.product.target) :
    C.product.symm (ψ.action g x) = (g*(C.product.symm x).1,(C.product.symm x).2) := by
  have hy := C.product.map_target hx
  have hξ : (C.product.symm x).2 ∈ C.U := (C.source_eq ▸ hy).2
  have hz : (g*(C.product.symm x).1,(C.product.symm x).2) ∈ C.product.source :=
    C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩
  have H : C.product (g*(C.product.symm x).1,(C.product.symm x).2) = ψ.action g x := by
    rw [C.equivariant _ _ hξ,ψ.mul]
    rw [← C.equivariant (C.product.symm x).1 _ hξ,C.product.right_inv hx]
  rw [← H]
  exact C.product.left_inv hz

/-- Every point of the actual constructed region is a REGULAR point of
its original moment, not merely the selected central point. -/
theorem moment_regular_on_region (C : EquivariantMomentProduct ψ μ p) {x : M}
    (hx : x ∈ C.product.target) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ x) := by
  have he : C.product.MDifferentiable (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) 𝓘(ℝ,E) :=
    ⟨C.smooth.mdifferentiableOn (by simp),C.inverse_smooth.mdifferentiableOn (by simp)⟩
  let B : E ≃L[ℝ] (D × (D →L[ℝ] ℝ)) := he.symm.mfderiv hx
  let coord : M → D →L[ℝ] ℝ := fun y ↦ (C.product.symm y).2
  have hEq : μ =ᶠ[nhds x] coord := by
    filter_upwards [C.product.open_target.mem_nhds hx] with y hy
    exact (inverse_base_eq_moment C hy).symm
  have hchain : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) coord x =
      (ContinuousLinearMap.snd ℝ D (D →L[ℝ] ℝ)).comp B.toContinuousLinearMap := by
    have h := mfderiv_comp x mdifferentiableAt_snd (he.mdifferentiableAt_symm hx)
    rw [mfderiv_snd] at h
    exact h
  have hμ := hEq.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,D →L[ℝ] ℝ))
  have hD := hμ.trans hchain
  intro ξ
  refine ⟨B.symm (0,ξ),?_⟩
  have h := congrArg (fun A : E →L[ℝ] (D →L[ℝ] ℝ) ↦ A (B.symm (0,ξ))) hD
  exact h.trans (by change (B (B.symm (0,ξ))).2 = ξ; rw [B.apply_symm_apply])

end CannasHarness.Chapter28MomentProductFibers

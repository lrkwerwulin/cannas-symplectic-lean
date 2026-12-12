import CannasHarness.Chapter28MomentGaugeLaw

/-! Actual restriction of the original equivariant product to a smaller
ordinary open base. No full global inverse-image region is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentProductRestriction
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}

/-- Same original functions, actually restricted open partial homeomorphism. -/
def restrictBase (C : EquivariantMomentProduct ψ μ p) (V : Set (D →L[ℝ] ℝ))
    (hV : IsOpen V) (hsub : V ⊆ C.U) (hp : μ p ∈ V) : EquivariantMomentProduct ψ μ p := by
  let d := C.product.restrOpen (univ ×ˢ V) (isOpen_univ.prod hV)
  have hsrc : d.source = univ ×ˢ V := by
    rw [OpenPartialHomeomorph.restrOpen_source,C.source_eq]
    ext x
    simp only [mem_inter_iff,mem_prod,mem_univ,true_and]
    exact and_iff_right_of_imp (hsub (a := x.2))
  have hsat (g : G) (x : M) (hx : x ∈ d.target) : ψ.action g x ∈ d.target := by
    change x ∈ C.product.target ∩ C.product.symm ⁻¹' (univ ×ˢ V) at hx
    change ψ.action g x ∈ C.product.target ∩ C.product.symm ⁻¹' (univ ×ˢ V)
    refine ⟨C.saturated g x hx.1,?_⟩
    change C.product.symm (ψ.action g x) ∈ univ ×ˢ V
    rw [inverse_action C g hx.1]
    exact ⟨mem_univ _,hx.2.2⟩
  refine ⟨V,hV,hp,d,hsrc,C.center,?_,?_,hsat,?_,?_⟩
  · intro g ξ hξ
    exact C.equivariant g ξ (hsub hξ)
  · intro g ξ hξ
    exact C.moment g ξ (hsub hξ)
  · exact C.smooth.mono (fun _ hx ↦ hx.1)
  · exact C.inverse_smooth.mono (fun _ hx ↦ hx.1)

@[simp] theorem restrictBase_U (C : EquivariantMomentProduct ψ μ p)
    (V : Set (D →L[ℝ] ℝ)) (hV : IsOpen V) (hsub : V ⊆ C.U) (hp : μ p ∈ V) :
    (restrictBase C V hV hsub hp).U = V := rfl

@[simp] theorem restrictBase_product (C : EquivariantMomentProduct ψ μ p)
    (V : Set (D →L[ℝ] ℝ)) (hV : IsOpen V) (hsub : V ⊆ C.U) (hp : μ p ∈ V) :
    (restrictBase C V hV hsub hp).product.toFun = C.product.toFun := rfl

end CannasHarness.Chapter28MomentProductRestriction

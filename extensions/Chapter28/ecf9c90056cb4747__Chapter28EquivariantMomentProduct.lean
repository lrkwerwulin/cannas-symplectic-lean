import CannasHarness.Chapter28TransverseMomentChart
import CannasHarness.CodexAIGCChapter23SaturatedSmoothSlice

/-!
# Actual equivariant moment-value product near a regular toric orbit

The output is an actual saturated open neighborhood V of the original orbit,
with smooth original-manifold coordinates G×U and the ORIGINAL moment as U
coordinate. V is NOT asserted to be the full inverse image of U, and the
symplectic form is not asserted to be standard in these coordinates.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28RegularToricFree
open CannasHarness.Chapter28TransverseMomentChart

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M] [CompactSpace M] [ConnectedSpace M] in
private theorem abelian_moment_invariant
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (hm : IsMomentMap ψ w μ) (g : G) (p : M) : μ (ψ.action g p) = μ p := by
  have had (h : G) (X : D) : adjointAtOne (D := D) h X = X := by
    have he : (fun k : G ↦ h*k*h⁻¹) = id := by
      funext k
      simp [mul_comm h k,mul_assoc]
    unfold adjointAtOne
    rw [he,mfderiv_id]
    rfl
  ext X
  exact (hm.equivariant g p X).trans (congrArg (μ p) (had g⁻¹ X))

/-- Actual smooth equivariant product with the ORIGINAL moment as base. -/
structure EquivariantMomentProduct (ψ : SmoothAction D G E M)
    (μ : M → D →L[ℝ] ℝ) (p : M) where
  U : Set (D →L[ℝ] ℝ)
  base_open : IsOpen U
  base_center : μ p ∈ U
  product : OpenPartialHomeomorph (G × (D →L[ℝ] ℝ)) M
  source_eq : product.source = univ ×ˢ U
  center : product (1,μ p) = p
  equivariant : ∀ (g : G) (ξ : D →L[ℝ] ℝ), ξ ∈ U →
    product (g,ξ) = ψ.action g (product (1,ξ))
  moment : ∀ (g : G) (ξ : D →L[ℝ] ℝ), ξ ∈ U → μ (product (g,ξ)) = ξ
  saturated : ∀ (g : G) (x : M), x ∈ product.target → ψ.action g x ∈ product.target
  smooth : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) 𝓘(ℝ,E) ∞ product product.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) ∞ product.symm product.target

/-- No local product, local section or free-action hypothesis is supplied. -/
theorem exists_equivariantMomentProduct
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
    (ht : IsSymplecticToric ψ w μ) (p : M)
    (hreg : Function.Surjective (momentLinear (E := E) μ p)) :
    Nonempty (EquivariantMomentProduct ψ μ p) := by
  obtain ⟨C⟩ := exists_transverseMomentChart ψ w μ ht p hreg
  have hfree : ∀ g : G, ψ.action g (chartSlice p C.K 0) = chartSlice p C.K 0 → g = 1 := by
    simpa only [chartSlice_zero] using regular_toric_point_free ψ w μ ht p hreg
  obtain ⟨W,d,hW,h0,hdsrc,hpt,hsat,hdeq,hdF,hdI⟩ :=
    exists_saturatedSmoothProduct ψ (chartSlice p C.K) 0 C.product C.product_center
      C.product_eq C.product_smooth C.product_inverse_smooth hfree
  let b := C.base.restrOpen W hW
  have hb0 : (0 : C.K) ∈ b.source := ⟨C.base_center_mem,h0⟩
  have hbCenter : b 0 = μ p := C.base_center
  have hbInv : b.symm (μ p) = 0 := by
    rw [← hbCenter]
    exact b.left_inv hb0
  let U := b.target
  have hU : IsOpen U := b.open_target
  have hpU : μ p ∈ U := by
    rw [← hbCenter]
    exact b.map_source hb0
  let q := (OpenPartialHomeomorph.refl G).prod b.symm
  let r := q.trans d
  have hrsrc : r.source = univ ×ˢ U := by
    ext t
    constructor
    · intro ht
      exact ht.1
    · rintro ⟨_,hξ⟩
      refine ⟨⟨mem_univ _,hξ⟩,?_⟩
      rw [hdsrc]
      exact ⟨mem_univ _,(b.map_target hξ).2⟩
  have hrEq (g : G) (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ U) :
      r (g,ξ) = ψ.action g (chartSlice p C.K (b.symm ξ)) := by
    change d (g,b.symm ξ) = ψ.action g (chartSlice p C.K (b.symm ξ))
    exact hdeq (hdsrc.symm ▸ (show (g,b.symm ξ) ∈ univ ×ˢ W from
      ⟨mem_univ _,(b.map_target hξ).2⟩))
  have hcenter : r (1,μ p) = p := by
    rw [hrEq 1 (μ p) hpU,ψ.one,hbInv,chartSlice_zero]
  have hequiv (g k : G) (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ U) :
      r (g*k,ξ) = ψ.action g (r (k,ξ)) := by
    rw [hrEq (g*k) ξ hξ,hrEq k ξ hξ,ψ.mul]
  have hmoment (g : G) (ξ : D →L[ℝ] ℝ) (hξ : ξ ∈ U) : μ (r (g,ξ)) = ξ := by
    rw [hrEq g ξ hξ,abelian_moment_invariant ψ w μ ht.moment_map]
    have hbs := b.map_target hξ
    calc
      μ (chartSlice p C.K (b.symm ξ)) = C.base (b.symm ξ) := (C.base_eq hbs.1).symm
      _ = b (b.symm ξ) := rfl
      _ = ξ := b.right_inv hξ
  have hsatR (g : G) (x : M) (hx : x ∈ r.target) : ψ.action g x ∈ r.target := by
    have hy : r.symm x ∈ r.source := r.map_target hx
    have hyU : (r.symm x).2 ∈ U := (hrsrc ▸ hy).2
    have hz : (g*(r.symm x).1,(r.symm x).2) ∈ r.source := by
      rw [hrsrc]
      exact ⟨mem_univ _,hyU⟩
    have htgt := r.map_source hz
    rw [hequiv g (r.symm x).1 (r.symm x).2 hyU,r.right_inv hx] at htgt
    exact htgt
  have hbF : ContMDiffOn 𝓘(ℝ,C.K) 𝓘(ℝ,D →L[ℝ] ℝ) ∞ b b.source :=
    (C.base_smooth.mono (fun _ hx ↦ hx.1)).congr (fun _ _ ↦ rfl)
  have hbI : ContMDiffOn 𝓘(ℝ,D →L[ℝ] ℝ) 𝓘(ℝ,C.K) ∞ b.symm b.target :=
    (C.base_inverse_smooth.mono (fun _ hx ↦ hx.1)).congr (fun _ _ ↦ rfl)
  have hqF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ))
      (𝓘(ℝ,D).prod 𝓘(ℝ,C.K)) ∞ q q.source :=
    contMDiff_fst.contMDiffOn.prodMk
      (hbI.comp contMDiff_snd.contMDiffOn (fun _ hx ↦ hx.2))
  have hqI : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,C.K))
      (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) ∞ q.symm q.target :=
    contMDiff_fst.contMDiffOn.prodMk
      (hbF.comp contMDiff_snd.contMDiffOn (fun _ hx ↦ hx.2))
  have hrF : ContMDiffOn (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) 𝓘(ℝ,E) ∞ r r.source :=
    hdF.comp (hqF.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  have hrI : ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,D →L[ℝ] ℝ)) ∞ r.symm r.target :=
    hqI.comp (hdI.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  refine ⟨⟨U,hU,hpU,r,hrsrc,hcenter,?_,hmoment,hsatR,hrF,hrI⟩⟩
  intro g ξ hξ
  simpa only [mul_one] using hequiv g 1 ξ hξ

end CannasHarness.Chapter28EquivariantMomentProduct

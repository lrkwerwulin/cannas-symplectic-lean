import CannasHarness.Chapter28MomentProductFibers

/-!
# Actual differential of the equivariant moment product

All differentials below are native manifold differentials of the original
product, action, moment and section. Right translation identifies the group
tangent at g with its original identity tangent; no arbitrary linear map
or supplied infinitesimal chart is used.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
local notation "IG" => 𝓘(ℝ,D)
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))
local notation "IM" => 𝓘(ℝ,E)

/-- Right multiplication differentiated in the fixed model, with no dependent codomain. -/
def rightDifferential (g h : G) : D →L[ℝ] D := mfderiv IG IG (fun k : G ↦ k*g) h

/-- Actual right-translation differential at the identity. -/
def groupShift (g : G) : D →L[ℝ] D := rightDifferential g 1

/-- The actual inverse right-translation differential at g. -/
def groupLog (g : G) : D →L[ℝ] D := rightDifferential g⁻¹ g

theorem groupLog_shift (g : G) (X : D) : groupLog g (groupShift g X) = X := by
  have hf : MDifferentiable IG IG (fun h : G ↦ h*g) :=
    (show ContMDiff IG IG ∞ _ from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have hi : MDifferentiable IG IG (fun h : G ↦ h*g⁻¹) :=
    (show ContMDiff IG IG ∞ _ from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have he : (fun h : G ↦ (h*g)*g⁻¹) = id := by funext h; simp [mul_assoc]
  have hc := mfderiv_comp 1 (hi (1*g)) (hf 1)
  change mfderiv IG IG (fun h : G ↦ (h*g)*g⁻¹) 1 = _ at hc
  rw [he,mfderiv_id] at hc
  have hh := congrArg (fun A : D →L[ℝ] D ↦ A X) hc
  change X = rightDifferential g⁻¹ (1*g) (groupShift g X) at hh
  simpa only [one_mul,groupLog] using hh.symm

theorem groupShift_log (g : G) (u : D) : groupShift g (groupLog g u) = u := by
  have hf : MDifferentiable IG IG (fun h : G ↦ h*g) :=
    (show ContMDiff IG IG ∞ _ from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have hi : MDifferentiable IG IG (fun h : G ↦ h*g⁻¹) :=
    (show ContMDiff IG IG ∞ _ from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have he : (fun h : G ↦ (h*g⁻¹)*g) = id := by funext h; simp [mul_assoc]
  have hc := mfderiv_comp g (hf (g*g⁻¹)) (hi g)
  change mfderiv IG IG (fun h : G ↦ (h*g⁻¹)*g) g = _ at hc
  rw [he,mfderiv_id] at hc
  have hh := congrArg (fun A : D →L[ℝ] D ↦ A u) hc
  change u = rightDifferential g (g*g⁻¹) (groupLog g u) at hh
  simpa only [mul_inv_cancel,groupShift] using hh.symm

/-- Original product differential in the original tangent models. -/
def productDifferential (C : EquivariantMomentProduct ψ μ p) (g : G) (ξ : D →L[ℝ] ℝ) :
    (D × (D →L[ℝ] ℝ)) →L[ℝ] E := mfderiv IP IM C.product (g,ξ)

/-- Original section differential, not a supplied horizontal lift. -/
def sectionDifferential (C : EquivariantMomentProduct ψ μ p) (ξ : D →L[ℝ] ℝ) :
    (D →L[ℝ] ℝ) →L[ℝ] E := mfderiv IB IM (momentSection C) ξ

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem product_mdifferentiableAt (C : EquivariantMomentProduct ψ μ p)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) : MDifferentiableAt IP IM C.product (g,ξ) := by
  exact ((C.smooth (g,ξ) (C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩)).contMDiffAt
    (C.product.open_source.mem_nhds (C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩))).mdifferentiableAt (by simp)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The vertical group differential is exactly the actual fundamental field. -/
theorem product_vertical (C : EquivariantMomentProduct ψ μ p)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (X : D) :
    productDifferential C g ξ (groupShift g X,0) =
      ψ.fundamental X (C.product (g,ξ)) := by
  let f : G → G × (D →L[ℝ] ℝ) := fun h ↦ (h*g,ξ)
  have hF : MDifferentiable IG IP f :=
    (show ContMDiff IG IP ∞ f from (contMDiff_id.mul contMDiff_const).prodMk contMDiff_const).mdifferentiable (by simp)
  have he : C.product ∘ f = (fun h : G ↦ ψ.action h (C.product (g,ξ))) := by
    funext h
    dsimp [f]
    rw [C.equivariant _ _ hξ,ψ.mul,← C.equivariant _ _ hξ]
  have hc := mfderiv_comp 1 (show MDifferentiableAt IP IM C.product (f 1) by
    simpa [f] using product_mdifferentiableAt C g hξ) (hF 1)
  rw [he] at hc
  have hd : mfderiv IG IP f 1 =
      (groupShift g).prod (0 : D →L[ℝ] (D →L[ℝ] ℝ)) := by
    dsimp [f,groupShift,rightDifferential]
    rw [mfderiv_prodMk ((show ContMDiff IG IG ∞ (fun h : G ↦ h*g) from contMDiff_id.mul contMDiff_const).mdifferentiableAt (by simp))
      (mdifferentiableAt_const),mfderiv_const]
  rw [hd] at hc
  have H := congrArg (fun A : D →L[ℝ] E ↦ A X) hc
  change ψ.fundamental X (C.product (g,ξ)) =
    productDifferential C (1*g) ξ (groupShift g X,0) at H
  simpa only [one_mul] using H.symm

omit [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The horizontal product differential is the actual translated section differential. -/
theorem product_horizontal (C : EquivariantMomentProduct ψ μ p)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (α : D →L[ℝ] ℝ) :
    productDifferential C g ξ (0,α) =
      mfderiv IM IM (ψ.action g) (momentSection C ξ) (sectionDifferential C ξ α) := by
  have hs : MDifferentiableAt IB IM (momentSection C) ξ :=
    ((momentSection_contMDiffOn C ξ hξ).contMDiffAt (C.base_open.mem_nhds hξ)).mdifferentiableAt (by simp)
  have ha : MDifferentiable IM IM (ψ.action g) :=
    (ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hpair : MDifferentiable IB IP (fun η : D →L[ℝ] ℝ ↦ (g,η)) :=
    (show ContMDiff IB IP ∞ _ from contMDiff_const.prodMk contMDiff_id).mdifferentiable (by simp)
  have he : C.product ∘ (fun η : D →L[ℝ] ℝ ↦ (g,η)) =ᶠ[𝓝 ξ]
      (ψ.action g) ∘ momentSection C := by
    filter_upwards [C.base_open.mem_nhds hξ] with η hη
    exact C.equivariant g η hη
  have hc := he.mfderiv_eq (I := IB) (I' := IM)
  rw [mfderiv_comp ξ (product_mdifferentiableAt C g hξ) (hpair ξ),
    mfderiv_comp ξ (ha _) hs] at hc
  have hd : mfderiv IB IP (fun η : D →L[ℝ] ℝ ↦ (g,η)) ξ =
      (0 : (D →L[ℝ] ℝ) →L[ℝ] D).prod (ContinuousLinearMap.id ℝ (D →L[ℝ] ℝ)) := by
    convert! (mfderiv_prodMk (f := fun _ : D →L[ℝ] ℝ ↦ g) (g := id)
      (x := ξ) mdifferentiableAt_const mdifferentiableAt_id) using 1
    simp only [mfderiv_const,mfderiv_id]
    ext β <;> rfl
  rw [hd] at hc
  have H := congrArg (fun A : (D →L[ℝ] ℝ) →L[ℝ] E ↦ A α) hc
  exact H

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Original moment differential in the chart is exactly the base projection. -/
theorem product_moment [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ)
    (g : G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U)
    (v : D × (D →L[ℝ] ℝ)) :
    mfderiv IM IB μ (C.product (g,ξ)) (productDifferential C g ξ v) = v.2 := by
  have he : μ ∘ C.product =ᶠ[𝓝 (g,ξ)] (Prod.snd : G × (D →L[ℝ] ℝ) → _) := by
    filter_upwards [C.product.open_source.mem_nhds
      (C.source_eq.symm ▸ (show (g,ξ) ∈ univ ×ˢ C.U from ⟨mem_univ _,hξ⟩))] with y hy
    exact C.moment y.1 y.2 (C.source_eq ▸ hy).2
  have hc := he.mfderiv_eq (I := IP) (I' := IB)
  rw [mfderiv_comp (g,ξ) (hm.smooth.mdifferentiableAt (by simp))
    (product_mdifferentiableAt C g hξ),mfderiv_snd] at hc
  exact congrArg (fun A : (D × (D →L[ℝ] ℝ)) →L[ℝ] (D →L[ℝ] ℝ) ↦ A v) hc

end CannasHarness.Chapter28MomentProductDifferential

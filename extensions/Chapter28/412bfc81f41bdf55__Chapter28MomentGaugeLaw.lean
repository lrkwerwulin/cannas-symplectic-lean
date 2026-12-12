import CannasHarness.Chapter28MomentProductPullback

/-!
# Actual smooth change of moment section and its exact base correction

This is a transformation law for an ACTUAL group-valued smooth h, not an
existence claim for a gauge solving the normalization equation. The sign
comes from the original Hamiltonian convention. Primitive/gauge existence
and canonical action-angle coordinates are not assumed or asserted.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentGaugeLaw
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentProductPullback
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p : M}
local notation "IB" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "IG" => 𝓘(ℝ,D)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))
local notation "IM" => 𝓘(ℝ,E)

/-- Actual new section in the ORIGINAL manifold. -/
def gaugeSection (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) (ξ : D →L[ℝ] ℝ) : M := C.product (h ξ,ξ)

/-- Actual Maurer differential of the chosen group-valued gauge. -/
def gaugeLog (h : (D →L[ℝ] ℝ) → G) (ξ : D →L[ℝ] ℝ) :
    (D →L[ℝ] ℝ) →L[ℝ] D :=
  (groupLog (h ξ)).comp (mfderiv IB IG h ξ)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeSection_moment (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) :
    μ (gaugeSection C h ξ) = ξ := C.moment (h ξ) ξ hξ

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem gaugeSection_contMDiffOn (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U) :
    ContMDiffOn IB IM ∞ (gaugeSection C h) C.U := by
  exact C.smooth.comp (hh.prodMk contMDiff_id.contMDiffOn)
    (fun ξ hξ ↦ C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem gaugeSection_mfderiv (C : EquivariantMomentProduct ψ μ p)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (α : D →L[ℝ] ℝ) :
    (show (D →L[ℝ] ℝ) →L[ℝ] E from mfderiv IB IM (gaugeSection C h) ξ) α =
      productDifferential C (h ξ) ξ (mfderiv IB IG h ξ α,α) := by
  have hsrc : (h ξ,ξ) ∈ C.product.source := C.source_eq.symm ▸ ⟨mem_univ _,hξ⟩
  have hp : MDifferentiableAt IP IM C.product (h ξ,ξ) :=
    ((C.smooth _ hsrc).contMDiffAt (C.product.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt IB IG h ξ :=
    ((hh ξ hξ).contMDiffAt (C.base_open.mem_nhds hξ)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (f := fun η : D →L[ℝ] ℝ ↦ (h η,η)) (g := C.product)
    ξ hp (hd.prodMk mdifferentiableAt_id)
  have H := congrArg (fun A : (D →L[ℝ] ℝ) →L[ℝ] E ↦ A α) hc
  have hpair : mfderiv IB IP (fun η : D →L[ℝ] ℝ ↦ (h η,η)) ξ =
      (show (D →L[ℝ] ℝ) →L[ℝ] D from mfderiv IB IG h ξ).prod
        (ContinuousLinearMap.id ℝ (D →L[ℝ] ℝ)) := by
    convert! mfderiv_prodMk hd (mdifferentiableAt_id (I := IB) (x := ξ)) using 1
    simp only [mfderiv_id]
    ext v <;> rfl
  rw [hpair] at H
  exact H

/-- Exact correction of the actual section pullback for every smooth
actual group-valued gauge. No equation for h is supplied as a conclusion. -/
theorem gaugeSection_pullback (C : EquivariantMomentProduct ψ μ p)
    (w : SymplecticForm E M) (hm : IsMomentMap ψ w μ) (hsym : ψ.IsSymplectic w)
    (h : (D →L[ℝ] ℝ) → G) (hh : ContMDiffOn IB IG ∞ h C.U)
    {ξ : D →L[ℝ] ℝ} (hξ : ξ ∈ C.U) (α β : D →L[ℝ] ℝ) :
    Form.eval₂ (Form.pullback (gaugeSection C h) w.form) ξ α β =
      β (gaugeLog h ξ α) - α (gaugeLog h ξ β) + Form.eval₂ (baseTwoForm C w) ξ α β := by
  have H := product_pullback C w hm hsym (h ξ) hξ
    (mfderiv IB IG h ξ α,α) (mfderiv IB IG h ξ β,β)
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (gaugeSection C h ξ)).compContinuousLinearMap
    (show (D →L[ℝ] ℝ) →L[ℝ] E from mfderiv IB IM (gaugeSection C h) ξ)) ![α,β] = _
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : (show (D →L[ℝ] ℝ) →L[ℝ] E from mfderiv IB IM (gaugeSection C h) ξ) ∘
      (![α,β] : Fin 2 → D →L[ℝ] ℝ) =
      ![productDifferential C (h ξ) ξ (mfderiv IB IG h ξ α,α),
        productDifferential C (h ξ) ξ (mfderiv IB IG h ξ β,β)] := by
    funext i; fin_cases i <;> exact gaugeSection_mfderiv C h hh hξ _
  rw [he]
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w.form (C.product (h ξ,ξ))).compContinuousLinearMap
    (productDifferential C (h ξ) ξ))
    ![(mfderiv IB IG h ξ α,α),(mfderiv IB IG h ξ β,β)] = _ at H
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at H
  have hp : productDifferential C (h ξ) ξ ∘
      (![(mfderiv IB IG h ξ α,α),(mfderiv IB IG h ξ β,β)] : Fin 2 → D × (D →L[ℝ] ℝ)) =
      ![productDifferential C (h ξ) ξ (mfderiv IB IG h ξ α,α),
        productDifferential C (h ξ) ξ (mfderiv IB IG h ξ β,β)] := by
    funext i; fin_cases i <;> rfl
  rw [hp] at H
  exact H

end CannasHarness.Chapter28MomentGaugeLaw

import CannasHarness.Chapter28MomentProductComparison

/-! A native chain/inverse-differential proof that the constructed actual
comparison preserves original forms when their actual product pullbacks agree.
The concrete two-original-manifold existence theorem supplies that equality
from the already CONSTRUCTED normalized charts, not as a new assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28MomentComparisonSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter28EquivariantMomentProduct
open CannasHarness.Chapter28MomentProductFibers
open CannasHarness.Chapter28MomentProductDifferential
open CannasHarness.Chapter28MomentProductPullback
open CannasHarness.Chapter28MomentProductComparison
variable {D G E F M N : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
variable {ψ₁ : SmoothAction D G E M} {μ₁ : M → D →L[ℝ] ℝ} {p₁ : M}
  {ψ₂ : SmoothAction D G F N} {μ₂ : N → D →L[ℝ] ℝ} {p₂ : N}
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D →L[ℝ] ℝ))
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

private theorem eval_comp₂ {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : W [⋀^Fin 2]→L[ℝ] ℝ) (L : V →L[ℝ] W) (u v : V) :
    (A.compContinuousLinearMap L) ![u,v] = A ![L u,L v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Equality of the two actual product pullbacks implies preservation of
original native forms by the actual inverse-chart comparison, on ALL tangent
pairs of the original source manifold. No abstract pullback law is assumed. -/
theorem momentComparison_pullback
    (C₁ : EquivariantMomentProduct ψ₁ μ₁ p₁) (C₂ : EquivariantMomentProduct ψ₂ μ₂ p₂)
    (w₁ : SymplecticForm E M) (w₂ : SymplecticForm F N)
    (hω : ∀ (g : G) (ξ : D →L[ℝ] ℝ), ξ ∈ C₁.U →
      ∀ u v : D × (D →L[ℝ] ℝ),
      productTwoForm C₁ w₁ (g,ξ) ![u,v] = productTwoForm C₂ w₂ (g,ξ) ![u,v])
    {x : M} (hx : x ∈ (momentComparison C₁ C₂).source) (u v : E) :
    Form.eval₂ (Form.pullback (momentComparison C₁ C₂) w₂.form) x u v =
      Form.eval₂ w₁.form x u v := by
  let y := C₁.product.symm x
  let d₁ := productDifferential C₁ y.1 y.2
  let d₂ := productDifferential C₂ y.1 y.2
  let i₁ : E →L[ℝ] (D × (D →L[ℝ] ℝ)) := mfderiv IM IP C₁.product.symm x
  have he₁ : C₁.product.MDifferentiable IP IM :=
    ⟨C₁.smooth.mdifferentiableOn (by simp),C₁.inverse_smooth.mdifferentiableOn (by simp)⟩
  have he₂ : C₂.product.MDifferentiable IP IN :=
    ⟨C₂.smooth.mdifferentiableOn (by simp),C₂.inverse_smooth.mdifferentiableOn (by simp)⟩
  have hξ : y.2 ∈ C₁.U := (C₁.source_eq ▸ C₁.product.map_target hx.1).2
  have hid : d₁.comp i₁ = ContinuousLinearMap.id ℝ E := he₁.comp_symm_deriv hx.1
  have hidu : d₁ (i₁ u) = u := congrArg (fun T : E →L[ℝ] E ↦ T u) hid
  have hidv : d₁ (i₁ v) = v := congrArg (fun T : E →L[ℝ] E ↦ T v) hid
  have hc : (show E →L[ℝ] F from mfderiv IM IN (momentComparison C₁ C₂) x) = d₂.comp i₁ :=
    mfderiv_comp (f := C₁.product.symm) (g := C₂.product) x
      (he₂.mdifferentiableAt hx.2) (he₁.mdifferentiableAt_symm hx.1)
  have hcu : (show E →L[ℝ] F from mfderiv IM IN (momentComparison C₁ C₂) x) u = d₂ (i₁ u) :=
    congrArg (fun T : E →L[ℝ] F ↦ T u) hc
  have hcv : (show E →L[ℝ] F from mfderiv IM IN (momentComparison C₁ C₂) x) v = d₂ (i₁ v) :=
    congrArg (fun T : E →L[ℝ] F ↦ T v) hc
  have H := hω y.1 y.2 hξ (i₁ u) (i₁ v)
  change ((show E [⋀^Fin 2]→L[ℝ] ℝ from w₁.form (C₁.product y)).compContinuousLinearMap d₁) ![i₁ u,i₁ v] =
    ((show F [⋀^Fin 2]→L[ℝ] ℝ from w₂.form (C₂.product y)).compContinuousLinearMap d₂) ![i₁ u,i₁ v] at H
  rw [eval_comp₂,eval_comp₂,hidu,hidv] at H
  have hpoint : C₁.product y = x := C₁.product.right_inv hx.1
  rw [hpoint] at H
  change ((show F [⋀^Fin 2]→L[ℝ] ℝ from w₂.form (momentComparison C₁ C₂ x)).compContinuousLinearMap
    (show E →L[ℝ] F from mfderiv IM IN (momentComparison C₁ C₂) x)) ![u,v] = _
  rw [eval_comp₂,hcu,hcv]
  exact H.symm

end CannasHarness.Chapter28MomentComparisonSymplectic

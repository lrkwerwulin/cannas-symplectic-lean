import CannasHarness.Chapter30MarkedActualSameMapRegularFiberComparison

/-! Compare the actual original two-forms on the exact paired fiber
parameterizations. This is a possibly degenerate form on a level,
not a symplectic form on a quotient or a quotient atlas. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 570000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function
open scoped ContDiff Manifold Topology

variable {G D E N₀ N₁ : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N₀] [NormedSpace ℝ N₀]
  [NormedAddCommGroup N₁] [NormedSpace ℝ N₁]
local notation "X" => (E × N₀)
local notation "Y" => (E × N₁)
local notation "Dual" => (D →L[ℝ] ℝ)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)

/-- Evaluate the actual same original signed pullback in the two
canonical fiber coordinates. The two derivatives here are those
of the actual ambient chart inverses along the same fixed
moment slice; neither a horizontal identification nor equal
restricted forms may be supplied. -/
theorem actual_matched_moment_level_slice_signed_pullback
    (ρ : G →* E ≃L[ℝ] E) (η₀ : G →* N₀ ≃L[ℝ] N₀) (η₁ : G →* N₁ ≃L[ℝ] N₁)
    {A : E → X ≃L[ℝ] Y} {U : Set E} {S₀ : Set X} {S₁ : Set Y} {x : E}
    {B₀ : X → Two} {B₁ : Y → Two'} {μ₀ : X → Dual} {μ₁ : Y → Dual}
    {d e : OpenPartialHomeomorph X Y}
    (H : MarkedActualConstructedMomentRestriction ρ η₀ η₁ A U S₀ S₁ x B₀ B₁ μ₀ μ₁ d e)
    {p : X} {a : OpenPartialHomeomorph X (Dual × (fderiv ℝ μ₀ p).ker)}
    {b : OpenPartialHomeomorph Y (Dual × (fderiv ℝ μ₀ p).ker)}
    (C : MarkedActualCommonRegularMomentChart e p μ₀ μ₁ a b) (t : Dual) :
    let K := (fderiv ℝ μ₀ p).ker
    let γ₀ : K → X := fun u => a.symm (t,u)
    let γ₁ : K → Y := fun u => b.symm (t,u)
    EqOn (fun u => (B₁ (γ₁ u)).compContinuousLinearMap (fderiv ℝ γ₁ u))
      (fun u => (B₀ (γ₀ u)).compContinuousLinearMap (fderiv ℝ γ₀ u))
      (markedNativeMomentSlice a t) := by
  let K := (fderiv ℝ μ₀ p).ker
  let γ₀ : K → X := fun u => a.symm (t,u)
  let γ₁ : K → Y := fun u => b.symm (t,u)
  change EqOn (fun u : K => (B₁ (γ₁ u)).compContinuousLinearMap (fderiv ℝ γ₁ u))
    (fun u : K => (B₀ (γ₀ u)).compContinuousLinearMap (fderiv ℝ γ₀ u))
    (markedNativeMomentSlice a t)
  intro u hu
  have hS : γ₀ u ∈ e.source := C.sourceIn (a.map_target hu)
  have hG : DifferentiableAt ℝ γ₀ u :=
    ((marked_native_moment_slice_inverse_contDiffOn a t C.sourceChartInverseSmooth u hu).contDiffAt
      ((markedNativeMomentSlice a t).2.mem_nhds hu)).differentiableAt (by simp)
  have hD : DifferentiableAt ℝ e (γ₀ u) :=
    ((H.forwardSmooth _ hS).contDiffAt (e.open_source.mem_nhds hS)).differentiableAt (by simp)
  have hEq : γ₁ = e ∘ γ₀ := funext fun v => congrFun C.inverseChartComparison (t,v)
  have hComp := (hD.hasFDerivAt.comp u hG.hasFDerivAt).fderiv
  change (B₁ (γ₁ u)).compContinuousLinearMap (fderiv ℝ γ₁ u) =
    (B₀ (γ₀ u)).compContinuousLinearMap (fderiv ℝ γ₀ u)
  rw [hEq,hComp]
  ext v
  exact congrArg (fun B : Two => B ((fderiv ℝ γ₀ u : K → X) ∘ v)) (H.forwardPullback hS)

end Cannas.ActualCoisotropicAffine

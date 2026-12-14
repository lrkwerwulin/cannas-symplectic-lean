import CannasHarness.Chapter30ActualKernelCrossBaseOperator

/-!
# True overlap of the framed kernel charts over native base charts

The partial homeomorphism has the exact two open product domains, and
its inverse is the swapped literal transition. Decoding either chart
gives the same actual dependent fibre vector of the original bundle family.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff Manifold

variable {B X E₀ E₁ : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  (c₀ c₁ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁)
  (Q : ∀ p, V p →L[ℝ] V p) (a₀ a₁ : X)

local notation "P₀" => (actualProjectionInBaseChart c₀ f₀ Q)
local notation "P₁" => (actualProjectionInBaseChart c₁ f₁ Q)
local notation "S₀" => (kernelTransport P₀ a₀)
local notation "S₁" => (kernelTransport P₁ a₁)
local notation "K₀" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₀ a₀)))
local notation "K₁" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (P₁ a₁)))
local notation "b" => (actualKernelBaseChange c₀ c₁)
local notation "b'" => (actualKernelBaseChange c₁ c₀)
local notation "A" => (actualCrossBaseFrameChange c₀ f₀ f₁)
local notation "W₀" => (crossBaseKernelWindow c₀ f₀ Q a₀)
local notation "W₁" => (crossBaseKernelWindow c₁ f₁ Q a₁)
local notation "D₀" => (crossBaseKernelDomain c₀ c₁ f₀ f₁ Q a₀ a₁)
local notation "D₁" => (crossBaseKernelDomain c₁ c₀ f₁ f₀ Q a₁ a₀)

def actualKernelBaseChartDecode (w : X × K₀) : Σ p : B, V p :=
  ⟨c₀.symm w.1, (f₀ (c₀.symm w.1)).symm (S₀ w.1 w.2)⟩

theorem actualKernelBaseChartDecode_kernel (w : X × K₀) (hw : w.1 ∈ W₀)
    (ha₀ : a₀ ∈ c₀.target) (idem₀ : ∀ p ∈ c₀.source, Q p * Q p = Q p) :
    let d := actualKernelBaseChartDecode c₀ f₀ Q a₀ w
    Q d.1 d.2 = 0 := by
  change Q (c₀.symm w.1) ((f₀ (c₀.symm w.1)).symm (S₀ w.1 w.2)) = 0
  apply (f₀ (c₀.symm w.1)).injective
  rw [map_zero]
  exact projectionTransport_maps_kernel (P₀ w.1) (P₀ a₀)
    (actualProjectionInBaseChart_idempotent c₀ f₀ Q w.1 (idem₀ _ (c₀.map_target hw.1)))
    (actualProjectionInBaseChart_idempotent c₀ f₀ Q a₀ (idem₀ _ (c₀.map_target ha₀))) w.2 w.2.2

/-- The decoder is the previously constructed literal kernel chart,
followed by the supplied intrinsic base and fibre coordinate inverses. -/
theorem actualKernelBaseChartDecode_uses_kernelChart [NormedSpace ℝ X] [CompleteSpace E₀] {n : ℕ∞ω}
    (hP₀ : ContDiffOn ℝ n P₀ c₀.target) (ha₀ : a₀ ∈ c₀.target)
    (idem₀ : ∀ p ∈ c₀.source, Q p * Q p = Q p) (w : W₀ × K₀) :
    let k := kernelChart P₀ c₀.target a₀ hP₀ ha₀ (fun x hx =>
      actualProjectionInBaseChart_idempotent c₀ f₀ Q x (idem₀ _ (c₀.map_target hx))) w
    actualKernelBaseChartDecode c₀ f₀ Q a₀ (w.1.1,w.2) =
      ⟨c₀.symm k.1.1, (f₀ (c₀.symm k.1.1)).symm k.1.2⟩ := rfl

theorem crossBaseKernelProduct_decodes_same (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
    (idem : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p)
    (w : X × K₀) (hw : w.1 ∈ D₀) :
    actualKernelBaseChartDecode c₁ f₁ Q a₁
      (crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ (idem _ (Or.inr (c₁.map_target ha₁))) w) =
    actualKernelBaseChartDecode c₀ f₀ Q a₀ w := by
  dsimp only [actualKernelBaseChartDecode, crossBaseKernelProduct]
  rw [crossBaseKernelCoefficient_value c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem hw,
    operator_apply_inverse_apply (S₁ (b w.1)) hw.2.2,
    actualKernelBaseChange_same_intrinsic c₀ c₁ hw.1.1,
    actualCrossBaseFrameChange, actualAmbientFrameChange_apply, ContinuousLinearEquiv.symm_apply_apply]

section NativeOverlap

variable [NormedSpace ℝ X] [ChartedSpace X B] [CompleteSpace E₀] [CompleteSpace E₁] {n : ℕ∞ω}
  (hc₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
  (hc₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
  (hP₀ : ContDiffOn ℝ n (actualProjectionInBaseChart c₀ f₀ Q) c₀.target)
  (hP₁ : ContDiffOn ℝ n (actualProjectionInBaseChart c₁ f₁ Q) c₁.target)
  (hA : ContDiffOn ℝ n (fun x => (actualCrossBaseFrameChange c₀ f₀ f₁ x : E₀ →L[ℝ] E₁))
    (actualKernelBaseChange c₀ c₁).source)
  (ha₀ : a₀ ∈ c₀.target) (ha₁ : a₁ ∈ c₁.target)
  (idem : ∀ p ∈ c₀.source ∪ c₁.source, Q p * Q p = Q p)

noncomputable def crossBaseKernelPartialHomeomorph :
    OpenPartialHomeomorph (X × K₀) (X × K₁) := by
  let h₀ := idem _ (Or.inl (c₀.map_target ha₀))
  let h₁ := idem _ (Or.inr (c₁.map_target ha₁))
  have hb := actualKernelBaseChange_contDiffOn c₀ c₁ hc₀ hc₁
  have hb' := actualKernelBaseChange_contDiffOn c₁ c₀ hc₁ hc₀
  have hA' := actualCrossBaseFrameChange_reverse_contDiffOn c₀ c₁ f₀ f₁ hb' hA
  have idem' : ∀ p ∈ c₁.source ∪ c₀.source, Q p * Q p = Q p := fun p hp => idem p (Or.symm hp)
  refine {
    toFun := crossBaseKernelProduct c₀ c₁ f₀ f₁ Q a₀ a₁ h₁
    invFun := crossBaseKernelProduct c₁ c₀ f₁ f₀ Q a₁ a₀ h₀
    source := Prod.fst ⁻¹' D₀
    target := Prod.fst ⁻¹' D₁
    map_source' := fun _ hx => crossBaseKernelDomain_mapsTo c₀ c₁ f₀ f₁ Q a₀ a₁ hx
    map_target' := fun _ hx => crossBaseKernelDomain_mapsTo c₁ c₀ f₁ f₀ Q a₁ a₀ hx
    left_inv' := fun x hx => crossBaseKernelProduct_leftInv c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem x hx
    right_inv' := fun y hy => crossBaseKernelProduct_leftInv c₁ c₀ f₁ f₀ Q a₁ a₀ ha₁ ha₀ idem' y hy
    open_source := (crossBaseKernelDomain_isOpen c₀ c₁ f₀ f₁ Q a₀ a₁ hP₀ hP₁).preimage continuous_fst
    open_target := (crossBaseKernelDomain_isOpen c₁ c₀ f₁ f₀ Q a₁ a₀ hP₁ hP₀).preimage continuous_fst
    continuousOn_toFun :=
      (crossBaseKernelProduct_contDiffOn c₀ c₁ f₀ f₁ Q a₀ a₁ hb hA hP₀ hP₁ h₁).continuousOn
    continuousOn_invFun :=
      (crossBaseKernelProduct_contDiffOn c₁ c₀ f₁ f₀ Q a₁ a₀ hb' hA' hP₁ hP₀ h₀).continuousOn
  }

local notation "e" => (crossBaseKernelPartialHomeomorph c₀ c₁ f₀ f₁ Q a₀ a₁
  hc₀ hc₁ hP₀ hP₁ hA ha₀ ha₁ idem)

theorem crossBaseKernelPartialHomeomorph_contDiffOn :
    ContDiffOn ℝ n e (e).source ∧ ContDiffOn ℝ n (e).symm (e).target :=
  ⟨crossBaseKernelProduct_contDiffOn c₀ c₁ f₀ f₁ Q a₀ a₁
      (actualKernelBaseChange_contDiffOn c₀ c₁ hc₀ hc₁) hA hP₀ hP₁ (idem _ (Or.inr (c₁.map_target ha₁))),
    crossBaseKernelProduct_contDiffOn c₁ c₀ f₁ f₀ Q a₁ a₀
      (actualKernelBaseChange_contDiffOn c₁ c₀ hc₁ hc₀)
      (actualCrossBaseFrameChange_reverse_contDiffOn c₀ c₁ f₀ f₁
        (actualKernelBaseChange_contDiffOn c₁ c₀ hc₁ hc₀) hA) hP₁ hP₀ (idem _ (Or.inl (c₀.map_target ha₀)))⟩

theorem crossBaseKernelPartialHomeomorph_decodes_same (w : X × K₀) (hw : w ∈ (e).source) :
    actualKernelBaseChartDecode c₁ f₁ Q a₁ (e w) =
      actualKernelBaseChartDecode c₀ f₀ Q a₀ w :=
  crossBaseKernelProduct_decodes_same c₀ c₁ f₀ f₁ Q a₀ a₁ ha₀ ha₁ idem w hw

end NativeOverlap

end Cannas.ActualMovingKernel

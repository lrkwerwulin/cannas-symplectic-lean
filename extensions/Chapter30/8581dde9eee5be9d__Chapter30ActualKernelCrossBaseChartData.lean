import CannasHarness.Chapter30ActualAmbientKernelFrameData
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The actual change of smooth base chart and intrinsic fibre equality

The two supplied native charts belong to the same base manifold; no
global normal bundle, fixed-base surrogate, or base transition is supplied.
The base change is the literal composition of the inverse and forward charts.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff Manifold

section Base

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  (c₀ c₁ : OpenPartialHomeomorph B X)

def actualKernelBaseChange : OpenPartialHomeomorph X X :=
  c₀.symm.trans c₁

local notation "b" => (actualKernelBaseChange c₀ c₁)

theorem actualKernelBaseChange_apply (x : X) : b x = c₁ (c₀.symm x) := rfl

theorem actualKernelBaseChange_reverse : actualKernelBaseChange c₁ c₀ = (b).symm := rfl

theorem actualKernelBaseChange_same_intrinsic {x : X} (hx : x ∈ (b).source) :
    c₁.symm (b x) = c₀.symm x := by
  rw [actualKernelBaseChange, OpenPartialHomeomorph.trans_source] at hx
  exact c₁.left_inv hx.2

/-- Base points where both original windows and the chart change apply. -/
def crossBasePairWindow (W₀ W₁ : Set X) : Set X :=
  ((b).source ∩ W₀) ∩ b ⁻¹' W₁

theorem crossBasePairWindow_mapsTo (W₀ W₁ : Set X) :
    MapsTo b (crossBasePairWindow c₀ c₁ W₀ W₁) (crossBasePairWindow c₁ c₀ W₁ W₀) := by
  intro x hx
  have hsrc : x ∈ (b).source := hx.1.1
  refine ⟨⟨(b).map_source hsrc, hx.2⟩, ?_⟩
  change (b).symm (b x) ∈ W₀
  rw [(b).left_inv hsrc]
  exact hx.1.2

theorem crossBasePairWindow_isOpen (W₀ W₁ : Set X) (h₀ : IsOpen W₀) (h₁ : IsOpen W₁) :
    IsOpen (crossBasePairWindow c₀ c₁ W₀ W₁) := by
  have h := ((b).continuousOn.isOpen_inter_preimage (b).open_source h₁).inter h₀
  simpa only [crossBasePairWindow, inter_right_comm] using h

end Base

section SmoothBase

variable {B X : Type*} [TopologicalSpace B] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [ChartedSpace X B] (c₀ c₁ : OpenPartialHomeomorph B X) {n : ℕ∞ω}

/-- Both directions are smooth because both are chart changes of the
actual given smooth atlas. The reverse follows by swapping the charts. -/
theorem actualKernelBaseChange_contDiffOn
    (h₀ : c₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B)
    (h₁ : c₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, X) n B) :
    ContDiffOn ℝ n (actualKernelBaseChange c₀ c₁) (actualKernelBaseChange c₀ c₁).source :=
  (contMDiffOn_of_mem_contDiffGroupoid (IsManifold.compatible_of_mem_maximalAtlas h₀ h₁)).contDiffOn

end SmoothBase

section Fibres

variable {B X E₀ E₁ : Type*} {V : B → Type*}
  [TopologicalSpace B] [TopologicalSpace X]
  [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  (c₀ c₁ : OpenPartialHomeomorph B X)
  (f₀ : ∀ p, V p ≃L[ℝ] E₀) (f₁ : ∀ p, V p ≃L[ℝ] E₁)
  (Q : ∀ p, V p →L[ℝ] V p)

def actualProjectionInBaseChart (x : X) : E₀ →L[ℝ] E₀ :=
  actualProjectionInFrame f₀ Q (c₀.symm x)

theorem actualProjectionInBaseChart_idempotent (x : X)
    (h : Q (c₀.symm x) * Q (c₀.symm x) = Q (c₀.symm x)) :
    actualProjectionInBaseChart c₀ f₀ Q x * actualProjectionInBaseChart c₀ f₀ Q x =
      actualProjectionInBaseChart c₀ f₀ Q x :=
  actualProjectionInFrame_idempotent f₀ Q (c₀.symm x) h

/-- The fibre change uses the common intrinsic point, read in the first
chart; it does not compare fibres over numerically equal coordinates. -/
def actualCrossBaseFrameChange (x : X) : E₀ ≃L[ℝ] E₁ :=
  actualAmbientFrameChange f₀ f₁ (c₀.symm x)

theorem actualCrossBaseFrameChange_reverse_at {x : X}
    (hx : x ∈ (actualKernelBaseChange c₀ c₁).source) :
    actualCrossBaseFrameChange c₁ f₁ f₀ (actualKernelBaseChange c₀ c₁ x) =
      (actualCrossBaseFrameChange c₀ f₀ f₁ x).symm := by
  unfold actualCrossBaseFrameChange
  rw [actualKernelBaseChange_same_intrinsic c₀ c₁ hx, actualAmbientFrameChange_reverse]

theorem actualCrossBaseProjections_intertwine {x : X}
    (hx : x ∈ (actualKernelBaseChange c₀ c₁).source) (v : E₀) :
    actualProjectionInBaseChart c₁ f₁ Q (actualKernelBaseChange c₀ c₁ x)
      (actualCrossBaseFrameChange c₀ f₀ f₁ x v) =
    actualCrossBaseFrameChange c₀ f₀ f₁ x (actualProjectionInBaseChart c₀ f₀ Q x v) := by
  unfold actualProjectionInBaseChart actualCrossBaseFrameChange
  rw [actualKernelBaseChange_same_intrinsic c₀ c₁ hx]
  exact actualProjectionInFrames_intertwine f₀ f₁ Q (c₀.symm x) v

end Fibres

end Cannas.ActualMovingKernel

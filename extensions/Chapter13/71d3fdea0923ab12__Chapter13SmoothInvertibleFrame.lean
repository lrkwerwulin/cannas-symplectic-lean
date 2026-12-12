import CannasHarness.Chapter13SmoothFrameChange
import CannasHarness.Chapter13ManifoldSymplecticGauge

/-! # Smooth adapted frames constructed from the actual local operator
The pointwise linear-equivalence witness is not assumed smooth. Both its
coefficient maps are identified with R and its native smooth inverse. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch13SmoothInvertibleFrame
open Ch13Bundle Ch13ActualFrameChange Ch13SmoothFrameChange Ch13ManifoldSymplecticGauge
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

/-- An arbitrary pointwise witness is sufficient; smoothness will be proved
from equality of its two coefficient maps, not asserted for this choice. -/
def selectedEquiv (U : Set M) (R : M → F →L[ℝ] F)
    (hi : ∀ x ∈ U, (R x).IsInvertible) (x : M) : F ≃L[ℝ] F := by
  classical
  exact if hx : x ∈ U then Classical.choose (hi x hx) else ContinuousLinearEquiv.refl ℝ F

omit [TopologicalSpace M] in
theorem selectedEquiv_coe (U : Set M) (R : M → F →L[ℝ] F)
    (hi : ∀ x ∈ U, (R x).IsInvertible) (x : M) (hx : x ∈ U) :
    (selectedEquiv U R hi x : F →L[ℝ] F) = R x := by
  classical
  simp only [selectedEquiv,dif_pos hx]
  exact Classical.choose_spec (hi x hx)

omit [TopologicalSpace M] in
theorem selectedEquiv_inverse (U : Set M) (R : M → F →L[ℝ] F)
    (hi : ∀ x ∈ U, (R x).IsInvertible) (x : M) (hx : x ∈ U) :
    ((selectedEquiv U R hi x).symm : F →L[ℝ] F) = (R x).inverse := by
  rw [← selectedEquiv_coe U R hi x hx,ContinuousLinearMap.inverse_equiv]

variable (B : M → Type*) [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℝ (B x)]
  [TopologicalSpace (TotalSpace F B)] [FiberBundle F B] [VectorBundle ℝ F B]
  [ContMDiffVectorBundle ∞ F B 𝓘(ℝ,E)]

/-- A genuine smooth frame with inverse coordinates exactly the prescribed
invertible local change R. No new trivialization or smooth witness premise. -/
theorem frame_of_invertible [CompleteSpace F] (a : M) (U : Set M) (hU : IsOpen U)
    (hsub : U ⊆ (trivializationAt F B a).baseSet) (R : M → F →L[ℝ] F)
    (hR : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ R U)
    (hi : ∀ x ∈ U, (R x).IsInvertible) :
    ∃ f : SmoothBundleFrame (E := E) (F := F) B,
      f.chart.baseSet = U ∧
      letI := f.linear
      ∀ x ∈ U, ∀ v : F, f.chart.symmL ℝ x v =
        (trivializationAt F B a).symmL ℝ x (R x v) := by
  let A : M → F ≃L[ℝ] F := fun x => (selectedEquiv U R hi x).symm
  have hA : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => (A x : F →L[ℝ] F)) U :=
    (inverse_smooth hR hi).congr (fun x hx => selectedEquiv_inverse U R hi x hx)
  have hAi : ContMDiffOn IE 𝓘(ℝ,F →L[ℝ] F) ∞ (fun x => ((A x).symm : F →L[ℝ] F)) U := by
    apply hR.congr
    intro x hx
    change (selectedEquiv U R hi x : F →L[ℝ] F) = R x
    exact selectedEquiv_coe U R hi x hx
  refine ⟨smoothFrame B a U hU hsub A hA hAi,rfl,?_⟩
  intro x hx v
  change (changeFrame B a U hU hsub A hA.continuousOn hAi.continuousOn).symmL ℝ x v = _
  rw [changeFrame_inverse B a U hU hsub A hA.continuousOn hAi.continuousOn x hx]
  have he := DFunLike.congr_fun (selectedEquiv_coe U R hi x hx) v
  change (selectedEquiv U R hi x) v = R x v at he
  change (trivializationAt F B a).symmL ℝ x ((selectedEquiv U R hi x) v) = _
  rw [he]
end CannasHarness.Smooth.Ch13SmoothInvertibleFrame

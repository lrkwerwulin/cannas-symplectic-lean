import CannasHarness.Chapter30ActualMovingKernelChangeOperator

/-!
# One actual ambient projection in two given frames

The two fibre frames are on the same dependent ambient fibre, over the
same base. Their change and the two expressions for the intrinsic projection
are constructed by conjugation. No agreement between the two expressions
is assumed, and no ambient global bundle is constructed here.
-/

namespace Cannas.ActualMovingKernel

open Set
open scoped ContDiff

variable {X E₀ E₁ : Type*} {V : X → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  (f₀ : ∀ x, V x ≃L[ℝ] E₀) (f₁ : ∀ x, V x ≃L[ℝ] E₁)
  (Q : ∀ x, V x →L[ℝ] V x)

def actualAmbientFrameChange (x : X) : E₀ ≃L[ℝ] E₁ :=
  (f₀ x).symm.trans (f₁ x)

theorem actualAmbientFrameChange_apply (x : X) (v : E₀) :
    actualAmbientFrameChange f₀ f₁ x v = f₁ x ((f₀ x).symm v) := rfl

theorem actualAmbientFrameChange_symm_apply (x : X) (v : E₁) :
    (actualAmbientFrameChange f₀ f₁ x).symm v = f₀ x ((f₁ x).symm v) := rfl

theorem actualAmbientFrameChange_reverse (x : X) :
    actualAmbientFrameChange f₁ f₀ x = (actualAmbientFrameChange f₀ f₁ x).symm := by
  ext v
  rfl

/-- The actual expression of the same endomorphism in one of its given frames. -/
def actualProjectionInFrame (x : X) : E₀ →L[ℝ] E₀ :=
  (f₀ x : V x →L[ℝ] E₀).comp ((Q x).comp ((f₀ x).symm : E₀ →L[ℝ] V x))

theorem actualProjectionInFrame_apply (x : X) (v : E₀) :
    actualProjectionInFrame f₀ Q x v = f₀ x (Q x ((f₀ x).symm v)) := rfl

theorem actualProjectionInFrame_idempotent (x : X) (h : Q x * Q x = Q x) :
    actualProjectionInFrame f₀ Q x * actualProjectionInFrame f₀ Q x =
      actualProjectionInFrame f₀ Q x := by
  apply ContinuousLinearMap.ext
  intro v
  change f₀ x (Q x ((f₀ x).symm (f₀ x (Q x ((f₀ x).symm v))))) =
    f₀ x (Q x ((f₀ x).symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have he := congrArg (fun T : V x →L[ℝ] V x => T ((f₀ x).symm v)) h
  change Q x (Q x ((f₀ x).symm v)) = Q x ((f₀ x).symm v) at he
  rw [he]

/-- This identity follows from the two actual coordinate definitions. -/
theorem actualProjectionInFrames_intertwine (x : X) (v : E₀) :
    actualProjectionInFrame f₁ Q x (actualAmbientFrameChange f₀ f₁ x v) =
      actualAmbientFrameChange f₀ f₁ x (actualProjectionInFrame f₀ Q x v) := by
  change f₁ x (Q x ((f₁ x).symm (f₁ x ((f₀ x).symm v)))) =
    f₁ x ((f₀ x).symm (f₀ x (Q x ((f₀ x).symm v))))
  simp

theorem actualProjectionInFrames_conjugate (x : X) :
    actualProjectionInFrame f₁ Q x =
      (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁).comp
        ((actualProjectionInFrame f₀ Q x).comp
          ((actualAmbientFrameChange f₀ f₁ x).symm : E₁ →L[ℝ] E₀)) := by
  apply ContinuousLinearMap.ext
  intro v
  have h := actualProjectionInFrames_intertwine f₀ f₁ Q x ((actualAmbientFrameChange f₀ f₁ x).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace E₀]

/-- The inverse of the actual given invertible transition is C^n, and no
separate inverse smoothness assumption is needed. -/
theorem actualAmbientFrameInverse_contDiffOn {n : ℕ∞ω} {U : Set X}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U) :
    ContDiffOn ℝ n (fun x => ((actualAmbientFrameChange f₀ f₁ x).symm : E₁ →L[ℝ] E₀)) U := by
  intro x hx
  have h := (contDiffAt_map_inverse (n := n) (actualAmbientFrameChange f₀ f₁ x)).comp_contDiffWithinAt x (hA x hx)
  simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using h

theorem actualAmbientFrameReverse_contDiffOn {n : ℕ∞ω} {U : Set X}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U) :
    ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₁ f₀ x : E₁ →L[ℝ] E₀)) U := by
  simpa only [actualAmbientFrameChange_reverse f₀ f₁] using
    actualAmbientFrameInverse_contDiffOn f₀ f₁ hA

theorem actualProjectionSecondFrame_contDiffOn {n : ℕ∞ω} {U : Set X}
    (hA : ContDiffOn ℝ n (fun x => (actualAmbientFrameChange f₀ f₁ x : E₀ →L[ℝ] E₁)) U)
    (hP : ContDiffOn ℝ n (actualProjectionInFrame f₀ Q) U) :
    ContDiffOn ℝ n (actualProjectionInFrame f₁ Q) U := by
  have h := hA.clm_comp (hP.clm_comp (actualAmbientFrameInverse_contDiffOn f₀ f₁ hA))
  exact h.congr (fun x _ => actualProjectionInFrames_conjugate f₀ f₁ Q x)

end Smooth

end Cannas.ActualMovingKernel

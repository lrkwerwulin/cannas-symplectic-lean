import CannasHarness.Chapter24ActualCompactFreeRegularWindow
import CannasHarness.Chapter30ActualSliceLevelNativeTangentKernel

/-! Comparing the genuine inherited open-subtype tangent space with
the original ambient tangent uses the actual inclusion charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Filter Topology Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualOpenLevel

variable {E M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

variable (U : Opens M)

/-- Derivative of the true open-subtype inclusion is bijective,
proven via its literal inverse on the original open set. -/
theorem actual_openInclusion_derivative_bijective (p : U) :
    Bijective (show E →L[ℝ] E from mfderiv IE IE (Subtype.val : U → M) p) := by
  classical
  let i : U → M := Subtype.val
  let j : M → U := fun x ↦ if h : x ∈ U then ⟨x,h⟩ else p
  have hi : ContMDiff IE IE ∞ i := contMDiff_subtype_val
  have hjp : j p.val = p := by
    unfold j
    rw [dif_pos p.property]
  have h₁ : i ∘ j =ᶠ[𝓝 p.val] id := by
    filter_upwards [U.isOpen.mem_nhds p.property] with x hx
    change (if h : x ∈ U then (⟨x,h⟩ : U) else p).val = x
    exact congrArg (Subtype.val : U → M) (dif_pos hx)
  have h₂ : j ∘ i = id := by
    funext x
    change (if h : x.val ∈ U then (⟨x.val,h⟩ : U) else p) = x
    rw [dif_pos x.property]
  have hj : ContMDiffAt IE IE ∞ j p.val :=
    (ContMDiffAt.subtypeVal_comp_iff U j p.val).mp (contMDiffAt_id.congr_of_eventuallyEq h₁)
  let A : E →L[ℝ] E := mfderiv IE IE i p
  let B : E →L[ℝ] E := mfderiv IE IE j p.val
  have d₁ := mfderiv_comp (I := IE) (I' := IE) (I'' := IE) p.val
    (hi.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  rw [h₁.mfderiv_eq,mfderiv_id,hjp] at d₁
  have d₂ := mfderiv_comp (I := IE) (I' := IE) (I'' := IE) p
    (hj.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [h₂,mfderiv_id] at d₂
  have hAB : RightInverse B A := fun v ↦ (DFunLike.congr_fun d₁ v).symm
  have hBA : LeftInverse B A := fun v ↦ (DFunLike.congr_fun d₂ v).symm
  exact ⟨hBA.injective,hAB.surjective⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "IF" => 𝓘(ℝ,F)

/-- Exact derivative transport for the unmodified restricted map. -/
theorem actual_openRestriction_derivative (f : M → F)
    (hf : ContMDiff IE IF ∞ f) (x : U) :
    (mfderiv IE IF (f ∘ (Subtype.val : U → M)) x : E →L[ℝ] F) =
      (mfderiv IE IF f x.val).comp (mfderiv IE IE (Subtype.val : U → M) x) := by
  have hi : ContMDiff IE IE ∞ (Subtype.val : U → M) := contMDiff_subtype_val
  exact mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))

/-- Surjectivity holds for the same restricted map in the actual
open-subtype manifold, with no chart rank compatibility assumed. -/
theorem actual_openRestriction_surjective (f : M → F) (hf : ContMDiff IE IF ∞ f)
    (x : U) (h : Surjective (mfderiv IE IF f x.val)) :
    Surjective (mfderiv IE IF (f ∘ (Subtype.val : U → M)) x) := by
  rw [actual_openRestriction_derivative U f hf x]
  have hi : Surjective (show E →L[ℝ] E from mfderiv IE IE (Subtype.val : U → M) x) :=
    (actual_openInclusion_derivative_bijective U x).2
  exact h.comp hi

#print axioms actual_openInclusion_derivative_bijective
#print axioms actual_openRestriction_derivative
#print axioms actual_openRestriction_surjective
end CannasHarness.Smooth.Ch24ActualOpenLevel

import CannasHarness.CodexAIGCChapter01Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29AuthorReducedNativePullbackCalculus
open CannasHarness.Smooth

variable {E₁ E₂ E₃ X Y T : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace X] [ChartedSpace E₁ X]
  [TopologicalSpace Y] [ChartedSpace E₂ Y]
  [TopologicalSpace T] [ChartedSpace E₃ T]
local notation "I₁" => 𝓘(ℝ,E₁)
local notation "I₂" => 𝓘(ℝ,E₂)
local notation "I₃" => 𝓘(ℝ,E₃)

variable {f : X → Y} {g : Y → T} {k : ℕ}

/-- Pointwise functoriality at the genuine differentiability points.
In particular this is usable in an open chart without extending local
chart regularity beyond the chart's source/target. -/
theorem authorReduced_pullback_comp_at (x : X)
    (hf : MDifferentiableAt I₁ I₂ f x) (hg : MDifferentiableAt I₂ I₃ g (f x))
    (η : Form E₃ T k) :
    (Form.pullback (E := E₁) (F := E₂) f (Form.pullback (E := E₂) (F := E₃) g η)) x =
      (Form.pullback (E := E₁) (F := E₃) (g ∘ f) η) x := by
  simp only [Form.pullback,mfderiv_comp x hg hf,Function.comp_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Genuine global smooth pullback composition for the native form
interface; the source derivative is the actual native derivative. -/
theorem authorReduced_pullback_comp
    (hf : ContMDiff I₁ I₂ ∞ f) (hg : ContMDiff I₂ I₃ ∞ g) (η : Form E₃ T k) :
    Form.pullback (E := E₁) (F := E₂) f (Form.pullback (E := E₂) (F := E₃) g η) =
      Form.pullback (E := E₁) (F := E₃) (g ∘ f) η := by
  funext x
  exact authorReduced_pullback_comp_at x (hf.contMDiffAt.mdifferentiableAt (by simp))
    (hg.contMDiffAt.mdifferentiableAt (by simp)) η

omit [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace T] [ChartedSpace E₃ T] in
/-- Cancellation for the actual map on the actual native fixed-degree form
fields when both points and native tangent vectors can be lifted. -/
theorem authorReduced_pullback_injective
    (hf : Surjective f) (hd : ∀ x, Surjective (mfderiv I₁ I₂ f x)) :
    Injective (Form.pullback (E := E₁) (F := E₂) (k := k) f) := by
  intro η θ hη
  funext y
  obtain ⟨x,rfl⟩ := hf y
  apply ContinuousAlternatingMap.ext
  intro v
  choose w hw using (fun i : Fin k ↦ hd x (v i))
  have h := DFunLike.congr_fun (congrFun hη x) w
  change (η (f x)) (fun i ↦ mfderiv I₁ I₂ f x (w i)) =
    (θ (f x)) (fun i ↦ mfderiv I₁ I₂ f x (w i)) at h
  simpa only [hw] using h

#print axioms authorReduced_pullback_comp_at
#print axioms authorReduced_pullback_comp
#print axioms authorReduced_pullback_injective
end CannasHarness.Chapter29AuthorReducedNativePullbackCalculus

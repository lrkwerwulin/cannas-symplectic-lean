import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! A genuine native smooth right-section germ splits the native differential.
This does not assume a normal-form or abstract submersion witness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Function Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28SmoothSectionSplitDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {K : ModelWithCorners ℝ F H}
  {X Q : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Q] [ChartedSpace E Q]

/-- Exact continuous linear right inverse of the native differential. -/
theorem split_mfderiv_of_smooth_right_section_germ
    (f : X → Q) (z : X) (s : Q → X)
    (hf : ContMDiff K 𝓘(ℝ,E) ∞ f)
    (hs : ContMDiffAt 𝓘(ℝ,E) K ∞ s (f z))
    (hz : s (f z) = z) (hRight : (f ∘ s) =ᶠ[𝓝 (f z)] id) :
    ∃ A : E →L[ℝ] F,
      (mfderiv K 𝓘(ℝ,E) f z : F →L[ℝ] E).comp A = ContinuousLinearMap.id ℝ E := by
  have hd := mfderiv_comp (f z) ((hf (s (f z))).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hi : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ s) (f z) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    hRight.mfderiv_eq.trans mfderiv_id
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (f ∘ s) (f z) : E →L[ℝ] E) =
    (mfderiv K 𝓘(ℝ,E) f (s (f z)) : F →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ,E) K s (f z) : E →L[ℝ] F) at hd
  rw [hz] at hd
  exact ⟨mfderiv 𝓘(ℝ,E) K s (f z),hd.symm.trans hi⟩

/-- Native differential surjectivity follows from an actual smooth section. -/
theorem surjective_mfderiv_of_smooth_right_section_germ
    (f : X → Q) (z : X) (s : Q → X)
    (hf : ContMDiff K 𝓘(ℝ,E) ∞ f)
    (hs : ContMDiffAt 𝓘(ℝ,E) K ∞ s (f z))
    (hz : s (f z) = z) (hRight : (f ∘ s) =ᶠ[𝓝 (f z)] id) :
    Surjective (mfderiv K 𝓘(ℝ,E) f z : F →L[ℝ] E) := by
  obtain ⟨A,hA⟩ := split_mfderiv_of_smooth_right_section_germ f z s hf hs hz hRight
  intro w
  exact ⟨A w,congrArg (fun B : E →L[ℝ] E ↦ B w) hA⟩

end CannasHarness.Chapter28SmoothSectionSplitDerivative

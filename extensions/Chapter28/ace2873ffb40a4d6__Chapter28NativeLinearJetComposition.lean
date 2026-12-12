import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! Narrow abstract native chain rule with explicit flat tangent maps.
Keep geometric expressions opaque when transporting original native jets. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeLinearJetComposition
variable {V D G : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]

/-- Native zero-jet composition through an ACTUAL continuous linear
map, with original tangent types explicitly fixed before rewriting. -/
theorem actual_native_comp_linear_jet (f : V→G)
    (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,D) ∞ f)
    (L : D→L[ℝ]V) (A : V→L[ℝ]D)
    (hj : (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,D) f 0 : V→L[ℝ]D)=A) :
    (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (f ∘ L) 0 : D→L[ℝ]D)=A.comp L := by
  have h0 : L (0 : D)=(0 : V) := map_zero L
  have hs : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,D) f (L 0) := by
    rw [h0]
    exact (hf 0).mdifferentiableAt (by simp)
  have h := mfderiv_comp (0 : D) hs L.differentiableAt.mdifferentiableAt
  change (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) (f ∘ L) 0 : D→L[ℝ]D)=
    (mfderiv 𝓘(ℝ,V) 𝓘(ℝ,D) f (L 0) : V→L[ℝ]D).comp
      (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,V) L 0 : D→L[ℝ]V) at h
  rw [h0,hj,mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at h
  exact h

end CannasHarness.Chapter28NativeLinearJetComposition

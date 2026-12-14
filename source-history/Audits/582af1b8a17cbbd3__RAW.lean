import CannasHarness.Chapter23ActualAddCircleAtlas

set_option autoImplicit false
set_option warningAsError true
open Set Filter
open scoped Manifold ContDiff Topology

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

theorem literal_addCircle_interval_overlap (p a b t : ℝ) [hp : Fact (0 < p)]
    (ht : t ∈ ((AddCircle.openPartialHomeomorphCoe p a).trans
      (AddCircle.openPartialHomeomorphCoe p b).symm).source) :
    let T := (AddCircle.openPartialHomeomorphCoe p a).trans
      (AddCircle.openPartialHomeomorphCoe p b).symm
    (∃ j : ℤ, (T : ℝ → ℝ) =ᶠ[𝓝 t] (fun u : ℝ => u + j • p)) ∧
      ContDiffOn ℝ ∞ T T.source ∧
      fderiv ℝ T t = ContinuousLinearMap.id ℝ ℝ :=
  ⟨actualCircleWindowTransition_eventually_translation p hp.out a b ht,
    actualCircleWindowTransition_contDiffOn p hp.out a b,
    actualCircleWindowTransition_fderiv p hp.out a b ht⟩

theorem literal_all_inverse_interval_windows_smooth_atlas (p : ℝ) [hp : Fact (0 < p)] :
    ∃ A : ChartedSpace ℝ (AddCircle p),
      letI := A
      IsManifold 𝓘(ℝ,ℝ) ∞ (AddCircle p) ∧
        ∀ a : ℝ, (AddCircle.openPartialHomeomorphCoe p a).symm ∈ atlas ℝ (AddCircle p) :=
  ⟨actualAddCircleChartedSpace p hp.out, actualAddCircle_isManifold p hp.out,
    fun a => actualAddCircleWindow_mem_atlas p hp.out a⟩

#print axioms literal_addCircle_interval_overlap
#print axioms literal_all_inverse_interval_windows_smooth_atlas
end CannasHarness.Raw

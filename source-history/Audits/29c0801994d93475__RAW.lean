import CannasHarness.HW23ActualFiniteOrderRigidity

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ChartedSpace IsManifold
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Audit.HW23ActualFiniteOrderRigidity
open CannasHarness.Smooth.HW23ActualFiniteOrderRigidity
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ (AddCircle (2 * Real.pi)) :=
  actualAddCircleChartedSpace _ Real.two_pi_pos

theorem actual_circle_element_identity_germ_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] (p : M)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gq : AddCircle (2 * Real.pi) × M => gq.1 +ᵥ gq.2))
    (g : AddCircle (2 * Real.pi)) (hp : g +ᵥ p = p)
    (hD : (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => g +ᵥ q) p) =
      ContinuousLinearMap.id ℝ E)
    (n : ℕ) (hn : n ≠ 0) (hg : n • g = 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ U, g +ᵥ q = q) ∧
      ∀ q ∈ U, ∀ k ∈ Finset.range n, (k • g) +ᵥ q ∈ (extChartAt 𝓘(ℝ,E) p).source :=
  finiteOrderCircleElement_fixes_open_of_tangentId p hA g hp hD n hn hg

#print axioms actual_circle_element_identity_germ_RAW
end CannasHarness.Audit.HW23ActualFiniteOrderRigidity

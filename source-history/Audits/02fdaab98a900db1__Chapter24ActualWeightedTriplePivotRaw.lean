import CannasHarness.Chapter24ActualWeightedTriplePivot

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

noncomputable section
open Set Filter Topology

namespace CannasHarness.RawChapter24ActualWeightedTriplePivot

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedTriplePivot

/-- The same finite unit on a true neighborhood witnesses the actual
three slice formulas. The assertions use the literal pivot coordinates
and original root-of-unity residual action. -/
theorem raw_weighted_triple_centered_constant_residual
    {n : ℕ} (w : Fin n → ℕ) (i j k : Fin n)
    (hji : j ≠ i) (hki : k ≠ i) (hj : 0 < w j) (hk : 0 < w k)
    (v₀ : Transverse i) (hvj : (sliceVector i v₀).val j ≠ 0)
    (hvk : (sliceVector i v₀).val k ≠ 0) :
    let r := fun v : Transverse i => centeredRoot (w j) ((sliceVector i v₀).val j) ((sliceVector i v).val j)
    let P := fun v : Transverse i => actualWeightedCrossPivotByRoot w i j (r v) v
    let s := fun v : Transverse i => centeredRoot (w k) ((sliceVector j (P v₀)).val k)
      ((sliceVector j (P v)).val k)
    let t := fun v : Transverse i => centeredRoot (w k) ((sliceVector i v₀).val k) ((sliceVector i v).val k)
    ∃ g : rootsOfUnity (w k) ℂ, ∀ᶠ v in 𝓝 v₀,
      ((sliceVector i v).val j ≠ 0 ∧ (sliceVector i v).val k ≠ 0) ∧
      ((g.val : ℂˣ) : ℂ) = (r v*s v)⁻¹*t v ∧
      residualScale w k g (actualWeightedCrossPivotByRoot w i k (t v) v) =
        actualWeightedCrossPivotByRoot w j k (s v) (P v) :=
  actualWeightedTriple_centered_residual_eventually_fixed w i j k hji hki hj hk v₀ ⟨hvj,hvk⟩

#print axioms raw_weighted_triple_centered_constant_residual

end CannasHarness.RawChapter24ActualWeightedTriplePivot

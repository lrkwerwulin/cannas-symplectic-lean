import CannasHarness.CodexAIGCUnnumbered15GlobalPointwise

/-! Cannas da Silva §14.2, printed p. 79 / PDF 87:b005, first display.
This is the section-level decomposition on an arbitrary almost complex
manifold, not an assertion about smooth eigenbundle trivializations. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch14SmoothTypes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth section of each native bidegree in total degree k. -/
abbrev SmoothComponents (J : AlmostComplexStructure E M) (k : ℕ) :=
  (i : Fin (k + 1)) → {a : ComplexForm E M k //
    a.IsSmooth ∧ a.HasBidegree J i.val (k - i.val)}

/-- Smooth summands of the specified bidegrees are unique. -/
theorem smoothComponents_unique (J : AlmostComplexStructure E M) {k : ℕ}
    (a b : SmoothComponents J k)
    (h : (∑ i, (a i).val) = ∑ i, (b i).val) : a = b := by
  have hab := Ch15GlobalPointwise.complexForm_bidegreeSum_unique J
    (fun i => (a i).val) (fun i => (b i).val)
    (fun i => (a i).property.2) (fun i => (b i).property.2) h
  funext i
  exact Subtype.ext (congrFun hab i)

/-- Exact finite direct-sum decomposition of smooth sections, expressed
as unique smooth summands. This has no integrability or paired-atlas
hypothesis and quantifies over all smooth complex-valued forms. -/
def smoothBidegreeDecompositionStatement [FiniteDimensional ℝ E] (J : AlmostComplexStructure E M) : Prop :=
  ∀ (k : ℕ) (A : ComplexForm E M k), A.IsSmooth →
    ∃! a : SmoothComponents J k, (∑ i, (a i).val) = A

#print axioms smoothComponents_unique
#print axioms smoothBidegreeDecompositionStatement

end CannasHarness.Smooth.Ch14SmoothTypes

import CannasHarness.CodexAIGCUnnumbered03
import CannasHarness.CodexAIGCCohomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Cannas da Silva §3.2, printed p. 17, PDF p. 25,
`cannas-lsg-2006:p000025:b006`: first sentence. These are the source
propositions, not proofs of the global primitive theorem. -/

set_option autoImplicit false

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual global degree-one de Rham quotient of a simply connected
smooth manifold vanishes. -/
def simplyConnected_deRhamOne_vanishesStatement : Prop :=
  SimplyConnectedSpace M → Subsingleton (DeRhamCohomology E M Set.univ 1)

/-- Every smooth closed one-form on a simply connected base is the actual
manifold differential of a globally defined smooth real-valued function.
The differential here is precisely the covector field defining the
generating graph in the same source block. -/
def simplyConnected_closedOneForm_hasPrimitiveStatement : Prop :=
  SimplyConnectedSpace M →
    ∀ μ : Form E M 1, μ.IsSmooth → μ.IsClosed →
      ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f ∧
        μ = cotangentGeneratingDifferential (E := E) f

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.simplyConnected_deRhamOne_vanishesStatement
#print axioms CannasHarness.Smooth.simplyConnected_closedOneForm_hasPrimitiveStatement

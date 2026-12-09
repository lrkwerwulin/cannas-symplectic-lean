import CannasHarness.CodexAIGCLagrangian

/-!
# Supplement to Cannas da Silva, Lecture 3

The unnumbered assertion immediately after Proposition 3.4 relates the
actual graph of a one-form in the cotangent bundle to its closedness.
Printed pp. 16–17 (PDF pp. 24–25) of the January 2006 version.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The literal image of the cotangent section associated to a one-form. -/
def cotangentSectionGraph (μ : Form E M 1) : Set (CotangentBundle E M) :=
  Set.range (cotangentSection μ)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- Projection restricts to the inverse of the graph parametrization. -/
theorem cotangentSection_proj_leftInverse (μ : Form E M 1) :
    Function.LeftInverse (fun p : CotangentBundle E M ↦ p.proj) (cotangentSection μ) :=
  fun _ ↦ rfl

/-- The graph is Lagrangian in the sense of Definition 3.3, with its parametrization
by the actual source manifold, after imposing the canonical cotangent symplectic form.
The same closed-embedding predicate and dimension convention are used in §3.3. -/
def IsLagrangianCotangentSectionGraph (μ : Form E M 1) : Prop :=
  IsClosedSmoothEmbedding (F := E) (E := CotangentModel E) (cotangentSection μ) ∧
    (2 * Module.finrank ℝ E = Module.finrank ℝ (CotangentModel E)) ∧
    (Form.pullback (E := E) (cotangentSection μ)
      (canonicalCotangentForm (E := E) (M := M)) : Form E M 2) = 0

/-- Unnumbered §3.2 statement, printed p. 17. Unlike Proposition 3.4, this is
an equivalence with closedness, not an equality for the tautological one-form. -/
def cotangentSectionGraphLagrangianIffClosedStatement (μ : Form E M 1) : Prop :=
  Form.IsSmooth μ → (IsLagrangianCotangentSectionGraph μ ↔ Form.IsClosed μ)

/-- The actual differential of a real-valued function as a covector field. -/
def cotangentGeneratingDifferential (f : M → ℝ) : Form E M 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p)

/-- Unnumbered §3.2 statement, printed p. 17: an exact graph is
Lagrangian on an arbitrary smooth base. -/
def cotangentGeneratingGraphLagrangianStatement (f : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    IsLagrangianCotangentSectionGraph (cotangentGeneratingDifferential (E := E) f)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.cotangentSection_proj_leftInverse
#print axioms CannasHarness.Smooth.cotangentSectionGraphLagrangianIffClosedStatement
#print axioms CannasHarness.Smooth.cotangentGeneratingGraphLagrangianStatement

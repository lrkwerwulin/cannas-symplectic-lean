import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Differential forms and symplectic manifolds

Cannas da Silva, January 2006, §1.3–1.4 and Theorem 8.1.
The model is a finite-dimensional real vector space with no boundary.
Differential forms use mathlib's actual tangent spaces and continuous
alternating maps. Closedness is expressed by the exterior derivative
of the coordinate pullback on each open chart target.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The field of alternating covariant tensors underlying a differential form. -/
abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p [⋀^Fin k]→L[ℝ] ℝ

namespace Form

variable {k : ℕ}

/-- The tensor pullback, evaluated using the manifold derivative of the map. -/
def pullback (f : M → N) (form : Form F N k) : Form E M k :=
  fun x ↦ (form (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)

/-- Coordinate coefficients, given by pullback along the inverse chart. -/
def inChart (form : Form E M k) (p : M) : E → E [⋀^Fin k]→L[ℝ] ℝ :=
  Form.pullback (E := E) (M := E) (chartAt E p).symm form

/-- Smoothness in the inverse coordinate charts of the given smooth atlas. -/
def IsSmooth (form : Form E M k) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (Form.inChart form p) (chartAt E p).target

/-- A de Rham form is closed when its coordinate exterior derivatives vanish. -/
def IsClosed (form : Form E M k) : Prop :=
  ∀ (p : M) (y : E), y ∈ (chartAt E p).target →
    extDerivWithin (Form.inChart form p) (chartAt E p).target y = 0

/-- The exterior derivative evaluated in the chart chosen at the evaluation point.
For smooth forms this is the usual coordinate formula for the de Rham differential. -/
def exteriorDerivative (form : Form E M k) : Form E M (k + 1) :=
  fun p ↦
    let e := chartAt E p
    let diff := extDerivWithin (Form.inChart form p) e.target (e p)
    diff.compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p)

/-- The pointwise evaluation of a two-form on an ordered pair of tangent vectors. -/
def eval₂ (form : Form E M 2) (p : M) (u v : TangentSpace 𝓘(ℝ, E) p) : ℝ :=
  form p ![u, v]

/-- The pointwise evaluation of a one-form. -/
def eval₁ (α : Form E M 1) (p : M) (v : TangentSpace 𝓘(ℝ, E) p) : ℝ :=
  α p ![v]

/-- Vanishing left radical at every point. -/
def IsNondegenerate (form : Form E M 2) : Prop :=
  ∀ (p : M) (u : TangentSpace 𝓘(ℝ, E) p),
    (∀ v, Form.eval₂ form p u v = 0) → u = 0

/-- Definition 1.5, physical page 14, blocks b003–b004. -/
def IsSymplectic (form : Form E M 2) : Prop :=
  Form.IsSmooth form ∧ Form.IsClosed form ∧ Form.IsNondegenerate form

end Form

/-- Definition 1.6, physical page 14, block b006.
The underlying manifold and its smooth structure are parameters of this type. -/
structure SymplecticForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] where
  form : Form E M 2
  isSymplectic : Form.IsSymplectic form

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Definition 1.7, physical page 15, block b002. -/
def IsSymplectomorphism (form : SymplecticForm E M) (η : SymplecticForm F N)
    (φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) : Prop :=
  Form.pullback φ η.form = form.form

/-- The standard model with coordinates ordered as `(x₁,…,xₙ,y₁,…,yₙ)`. -/
abbrev DarbouxModel (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)

/-- Evaluation of the constant form `∑ i, dxᵢ ∧ dyᵢ`. -/
def standardFormValue {n : ℕ} (u v : DarbouxModel n) : ℝ :=
  ∑ i : Fin n, (u.1 i * v.2 i - v.1 i * u.2 i)

/-- Theorem 8.1, physical pages 15 and 54, as a proposition.
The coordinate domain and target are open, the charts are smooth in both
directions, and the point is sent to the origin. -/
def darbouxStatement {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel n) X] [IsManifold 𝓘(ℝ, DarbouxModel n) ∞ X]
    (form : SymplecticForm (DarbouxModel n) X) : Prop :=
  ∀ p : X, ∃ e : OpenPartialHomeomorph X (DarbouxModel n),
    p ∈ e.source ∧ e p = 0 ∧
      ContMDiffOn 𝓘(ℝ, DarbouxModel n) 𝓘(ℝ, DarbouxModel n) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, DarbouxModel n) 𝓘(ℝ, DarbouxModel n) ∞ e.symm e.target ∧
      ∀ x ∈ e.source, ∀ u v : TangentSpace 𝓘(ℝ, DarbouxModel n) x,
        let de := mfderiv 𝓘(ℝ, DarbouxModel n) 𝓘(ℝ, DarbouxModel n) e x
        Form.eval₂ form.form x u v = standardFormValue (de u) (de v)

end CannasHarness.Smooth

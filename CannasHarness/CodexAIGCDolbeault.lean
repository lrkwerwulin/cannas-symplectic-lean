import CannasHarness.CodexAIGCCohomology
import CannasHarness.CodexAIGCKahler
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Complex differential forms and Dolbeault cohomology

Cannas da Silva, §§14.2–14.4, 15.1–15.3 and 17.1. A complex-valued
alternating form on the real tangent space identifies with its
complex multilinear extension to the complexification. Bidegree is
the corresponding eigenspace condition for J acting in every slot.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Complex-valued forms on the real tangent spaces. -/
abbrev ComplexForm (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (k : ℕ) :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p [⋀^Fin k]→L[ℝ] ℂ

namespace ComplexForm

variable {k : ℕ}

/-- Coordinate pullback of the complex-valued form. -/
def inChart (α : ComplexForm E M k) (p : M) (y : E) : E [⋀^Fin k]→L[ℝ] ℂ :=
  let e := (chartAt E p).symm
  (α (e y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y)

def IsSmooth (α : ComplexForm E M k) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (inChart α p) (chartAt E p).target

/-- The real exterior derivative, with values in ℂ. -/
def exteriorDerivative (α : ComplexForm E M k) : ComplexForm E M (k + 1) :=
  fun p ↦
    let e := chartAt E p
    (extDerivWithin (inChart α p) e.target (e p)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p)

/-- The eigenspace condition for type (r,s). A type-(r,s) form has
eigenvalue i(r−s) under the sum of J over the argument slots. -/
def HasBidegree (J : AlmostComplexStructure E M) (r s : ℕ) (α : ComplexForm E M k) :
    Prop :=
  r + s = k ∧ ∀ (p : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) p),
    (∑ j : Fin k, α p (Function.update v j (J.endomorphism p (v j)))) =
      Complex.I * ((r : ℂ) - (s : ℂ)) * α p v

/-- The projection of α to bidegree (i,k−i), specified by its unique
summand in the bidegree decomposition. -/
def IsComponent (J : AlmostComplexStructure E M) (α : ComplexForm E M k)
    (i : Fin (k + 1)) (β : ComplexForm E M k) : Prop :=
  ∃ a : Fin (k + 1) → ComplexForm E M k,
    (∀ j, HasBidegree J j.val (k - j.val) (a j)) ∧
    (∑ j, a j) = α ∧ a i = β

end ComplexForm

/-- Definition 14.1: the smooth forms of the specified bidegree. -/
abbrev FormsOfBidegree (J : AlmostComplexStructure E M) (r s : ℕ) :=
  {α : ComplexForm E M (r + s) // ComplexForm.IsSmooth α ∧ ComplexForm.HasBidegree J r s α}

/-- Definition of the Dolbeault derivative of a form of bidegree (r,s). -/
def IsDelBar {r s : ℕ} (J : AlmostComplexStructure E M)
    (α : ComplexForm E M (r + s)) (β : ComplexForm E M (r + (s + 1))) : Prop :=
  ComplexForm.IsComponent J (ComplexForm.exteriorDerivative α) ⟨r, by omega⟩ β

/-- The (r+1,s) component of the exterior derivative. -/
def IsDel {r s : ℕ} (J : AlmostComplexStructure E M)
    (α : ComplexForm E M (r + s)) (β : ComplexForm E M (r + (s + 1))) : Prop :=
  ComplexForm.IsComponent J (ComplexForm.exteriorDerivative α) ⟨r + 1, by omega⟩ β

/-- Source definition 15.3 of the z-derivative, acting on functions of a complex chart. -/
def dzCoordinate {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) : ℂ :=
  let df := fderiv ℝ f z
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j 1
  (df e - Complex.I * df (Complex.I • e)) / 2

/-- Source definition 15.3 of the conjugate-coordinate derivative. -/
def dConjugateZCoordinate {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) : ℂ :=
  let df := fderiv ℝ f z
  let e : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single j 1
  (df e + Complex.I * df (Complex.I • e)) / 2

/-- An actual complex manifold atlas inducing the specified real complex structure. -/
def HasInducingComplexAtlas (J : AlmostComplexStructure E M) : Prop :=
  ∃ (n : ℕ) (charts : ChartedSpace (EuclideanSpace ℂ (Fin n)) M),
    let C := EuclideanSpace ℂ (Fin n)
    letI : ChartedSpace C M := charts
    IsComplexManifold n M ∧
    ∀ p : M,
      let e := chartAt C p
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, C) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, C) 𝓘(ℝ, E) ∞ e.symm e.target ∧
      ∀ q ∈ e.source, ∀ u : TangentSpace 𝓘(ℝ, E) q,
        let de : E →L[ℝ] C := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, C) e q
        de (J.endomorphism q u) = Complex.I • de u

/-- Proposition 15.2. The real smooth structure is the one underlying
the given complex charts. -/
def canonicalAlmostComplexStatement {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℂ (Fin n)) X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ X] [IsComplexManifold n X] : Prop :=
  let C := EuclideanSpace ℂ (Fin n)
  ∃! J : AlmostComplexStructure C X, ∀ p q : X, q ∈ (chartAt C p).source →
    ∀ u : TangentSpace 𝓘(ℝ, C) q,
      let de : C →L[ℝ] C := mfderiv 𝓘(ℝ, C) 𝓘(ℝ, C) (chartAt C p) q
      de (J.endomorphism q u) = Complex.I • de u

/-- Vanishing of the Nijenhuis tensor, evaluated on arbitrary smooth vector fields. -/
def NijenhuisVanishes (J : AlmostComplexStructure E M) : Prop :=
  ∀ (X Y : SmoothVectorField E M) (p : M),
    let bracket := VectorField.mlieBracket 𝓘(ℝ, E)
    let jX := fun x ↦ J.endomorphism x (X.atPoint x)
    let jY := fun x ↦ J.endomorphism x (Y.atPoint x)
    bracket jX jY p - bracket X.atPoint Y.atPoint p -
      J.endomorphism p (bracket jX Y.atPoint p + bracket X.atPoint jY p) = 0

/-- The exterior derivative has only the two Dolbeault components. -/
def ExteriorDerivativeSplits (J : AlmostComplexStructure E M) : Prop :=
  ∀ (r s : ℕ) (α : FormsOfBidegree J r s),
    ∃ β γ : ComplexForm E M (r + (s + 1)),
      IsDel J α.1 β ∧ IsDelBar J α.1 γ ∧ ComplexForm.exteriorDerivative α.1 = β + γ

/-- The square of the Dolbeault derivative vanishes. -/
def DelBarSquaresToZero (J : AlmostComplexStructure E M) : Prop :=
  ∀ (r s : ℕ) (α : FormsOfBidegree J r s),
    ∃ β : ComplexForm E M (r + (s + 1)), IsDelBar J α.1 β ∧ IsDelBar J β 0

/-- The (2,0)-projection of the exterior derivative of a (0,1)-form vanishes. -/
def NoTwentyComponentOnZeroOne (J : AlmostComplexStructure E M) : Prop :=
  ∀ α : FormsOfBidegree J 0 1,
    ComplexForm.IsComponent J (ComplexForm.exteriorDerivative α.1) (2 : Fin 3) 0

/-- Theorem 15.4 (Newlander–Nirenberg), all the equivalences in the book. -/
def newlanderNirenbergStatement (J : AlmostComplexStructure E M) : Prop :=
  (HasInducingComplexAtlas J ↔ J.IsIntegrable) ∧
  (J.IsIntegrable ↔ NijenhuisVanishes J) ∧
  (J.IsIntegrable ↔ ExteriorDerivativeSplits J) ∧
  (J.IsIntegrable ↔ DelBarSquaresToZero J) ∧
  (J.IsIntegrable ↔ NoTwentyComponentOnZeroOne J)

/-- A smooth closed complex-valued form in the de Rham complex. -/
def complexDeRhamCocycles (k : ℕ) : Submodule ℂ (ComplexForm E M k) :=
  Submodule.span ℂ {α | ComplexForm.IsSmooth α ∧ ComplexForm.exteriorDerivative α = 0}

/-- The image of d on the complex-valued forms. -/
def complexDeRhamBoundaries : (k : ℕ) → Submodule ℂ (ComplexForm E M k)
  | 0 => ⊥
  | k + 1 => Submodule.span ℂ {α | ∃ β : ComplexForm E M k,
      ComplexForm.IsSmooth β ∧ α = ComplexForm.exteriorDerivative β}

abbrev ComplexDeRhamCohomology (k : ℕ) :=
  cohomologyQuotient (complexDeRhamCocycles (E := E) (M := M) k)
    (complexDeRhamBoundaries (E := E) (M := M) k)

/-- The kernel in the Dolbeault complex, as a submodule of complex-valued forms. -/
def dolbeaultCocycles (J : AlmostComplexStructure E M) (r s : ℕ) :
    Submodule ℂ (ComplexForm E M (r + s)) :=
  Submodule.span ℂ {α | ComplexForm.IsSmooth α ∧ ComplexForm.HasBidegree J r s α ∧
    IsDelBar (r := r) (s := s) J α 0}

/-- The image of the preceding Dolbeault differential. -/
def dolbeaultBoundaries (J : AlmostComplexStructure E M) (r : ℕ) :
    (s : ℕ) → Submodule ℂ (ComplexForm E M (r + s))
  | 0 => ⊥
  | s + 1 => Submodule.span ℂ {α | ∃ β : FormsOfBidegree J r s, IsDelBar J β.1 α}

abbrev DolbeaultCohomology (J : AlmostComplexStructure E M) (r s : ℕ) :=
  cohomologyQuotient (dolbeaultCocycles J r s) (dolbeaultBoundaries J r s)

/-- Theorem 17.1: decomposition, conjugate symmetry and finite dimension.
The displayed product is a finite direct sum. The real-linear map
intertwining multiplication by i and −i expresses complex conjugation. -/
def hodgeDecompositionStatement [CompactSpace M] (J : AlmostComplexStructure E M)
    (w : SymplecticForm E M) : Prop :=
  IsKahler J w →
  (∀ k : ℕ, letI : ∀ r : Fin (k + 1), AddCommGroup (DolbeaultCohomology J r.val (k - r.val)) :=
      fun r ↦ inferInstance
    letI : ∀ r : Fin (k + 1), Module ℂ (DolbeaultCohomology J r.val (k - r.val)) :=
      fun r ↦ inferInstance
    Nonempty (ComplexDeRhamCohomology (E := E) (M := M) k ≃ₗ[ℂ]
      (∀ r : Fin (k + 1), DolbeaultCohomology J r.val (k - r.val)))) ∧
  (∀ r s : ℕ, ∃ e : DolbeaultCohomology J r s ≃ₗ[ℝ] DolbeaultCohomology J s r,
    ∀ x, e (Complex.I • x) = -Complex.I • e x) ∧
  ∀ r s : ℕ, FiniteDimensional ℂ (DolbeaultCohomology J r s)

/-- Definition 17.4: a global proper Kähler exhaustion potential. -/
def IsStein (J : AlmostComplexStructure E M) (w : SymplecticForm E M) : Prop :=
  IsKahler J w ∧ ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ ∧
    Filter.Tendsto ρ (Filter.cocompact M) Filter.atTop ∧ w.form = potentialForm J ρ

end CannasHarness.Smooth

import CannasHarness.CodexAIGCAlmostComplex
import CannasHarness.CodexAIGCMomentMaps

/-!
# Connections and moment-map existence

Cannas da Silva, §§25.1–25.4 and §§26.3–26.4. The degree-one and
degree-two Lie algebra cohomology assumptions use the explicit cocycle
and coboundary conditions for trivial real coefficients.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B]

/-- Vertical tangent vectors in the principal bundle. -/
def verticalSpace (π : M → B) (p : M) : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p) :=
  LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) π p).toLinearMap

/-- Definition 25.2. The range of the smooth idempotent is the horizontal
subbundle and its kernel is the vertical subbundle. -/
structure IsEhresmannConnection (ψ : SmoothAction D G E M) (π : M → B)
    (P : TangentEndomorphism E M) : Prop where
  smooth : ∀ p : M, ContDiffOn ℝ ∞ (TangentEndomorphism.inChart P p) (chartAt E p).target
  idempotent : ∀ p : M, ∀ v : TangentSpace 𝓘(ℝ, E) p, P p (P p v) = P p v
  vertical : ∀ p : M, LinearMap.ker (P p).toLinearMap = verticalSpace (F := F) π p
  invariant : ∀ (g : G) (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
    let dg := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.action g) p
    dg (P p v) = P (ψ.action g p) (dg v)

/-- A Lie-algebra-valued one-form, with the Lie algebra regarded as the
tangent space at the unit. -/
abbrev LieValuedOneForm (E M D : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] D

/-- Coordinate coefficients of the covector field. -/
def LieValuedOneForm.inChart (A : LieValuedOneForm E M D) (p : M) (y : E) : E →L[ℝ] D :=
  let e := (chartAt E p).symm
  (A (e y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y)

/-- Definition 25.3, including the equivariance and normalization
conditions on the following physical page. -/
structure IsConnectionForm (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D) : Prop where
  smooth : ∀ p : M, ContDiffOn ℝ ∞ (LieValuedOneForm.inChart A p) (chartAt E p).target
  equivariant : ∀ (g : G) (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
    let dg := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ψ.action g) p
    A (ψ.action g p) (dg v) = adjointAtOne (D := D) g (A p v)
  vertical : ∀ (X : TangentSpace 𝓘(ℝ, D) (1 : G)) (p : M), A p (ψ.fundamental X p) = X

/-- Definition 25.4. Compute dA in coordinates and evaluate it on the
horizontal parts v − (A(v))♯ of both tangent arguments. -/
def connectionCurvature (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D)
    (p : M) (u v : TangentSpace 𝓘(ℝ, E) p) : D :=
  let e := chartAt E p
  let coord := fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E D (0 : Fin 1)
    (LieValuedOneForm.inChart A p y)
  let de := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e p
  extDerivWithin coord e.target (e p)
    ![de (u - ψ.fundamental (A p u) p), de (v - ψ.fundamental (A p v) p)]

/-- Definition 25.5. -/
def IsFlatConnection (ψ : SmoothAction D G E M) (A : LieValuedOneForm E M D) : Prop :=
  IsConnectionForm ψ A ∧
    ∀ (p : M) (u v : TangentSpace 𝓘(ℝ, E) p), connectionCurvature ψ A p u v = 0

/-- Definition 25.6. Commuting with the left action and inducing the
identity on the base are stated as equations of maps. -/
def IsGaugeTransformation (ψ : SmoothAction D G E M) (π : M → B)
    (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  (∀ (g : G) (p : M), f (ψ.action g p) = ψ.action g (f p)) ∧
  ∀ p : M, π (f p) = π p

/-- The underlying type of the gauge group. -/
abbrev GaugeTransformations (ψ : SmoothAction D G E M) (π : M → B) :=
  {f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // IsGaugeTransformation ψ π f}

/-- Left invariant fields are obtained from the differential of translation. -/
def leftInvariantField (X : TangentSpace 𝓘(ℝ, D) (1 : G)) (g : G) :
    TangentSpace 𝓘(ℝ, D) g :=
  mfderiv 𝓘(ℝ, D) 𝓘(ℝ, D) (fun h : G ↦ g * h) 1 X

/-- Lie bracket on the tangent space at the unit. -/
def lieBracketAtUnit (X Y : D) : D :=
  VectorField.mlieBracket 𝓘(ℝ, D) (leftInvariantField (G := G) X)
    (leftInvariantField (G := G) Y) 1

/-- Degree-one cohomology vanishes if all real one-cocycles are zero. -/
def LieH1Vanishes : Prop :=
  ∀ β : Module.Dual ℝ D, (∀ X Y : D, β (lieBracketAtUnit (G := G) X Y) = 0) → β = 0

/-- Degree-two cohomology vanishes if every alternating real two-cocycle is a coboundary. -/
def LieH2Vanishes : Prop :=
  let bracket := lieBracketAtUnit (D := D) (G := G)
  ∀ c : LinearMap.BilinForm ℝ D, c.IsAlt →
    (∀ X Y Z : D, c (bracket X Y) Z + c (bracket Y Z) X + c (bracket Z X) Y = 0) →
    ∃ β : Module.Dual ℝ D, ∀ X Y : D, c X Y = -β (bracket X Y)

/-- The compact Lie group's algebra is semisimple in the book's
equivalent formulation as perfectness. -/
def IsSemisimple : Prop :=
  Submodule.span ℝ (range (fun xy : D × D ↦ lieBracketAtUnit (G := G) xy.1 xy.2)) = ⊤

/-- Theorem 26.2. The connected-group convention of §26.1 is used. -/
def momentMapExistenceStatement [ConnectedSpace G] (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) : Prop :=
  LieH1Vanishes (D := D) (G := G) → LieH2Vanishes (D := D) (G := G) →
  ψ.IsSymplectic w → ψ.IsHamiltonian w

/-- Theorem 26.3 (Whitehead lemmas for compact Lie groups). -/
def whiteheadStatement [CompactSpace G] : Prop :=
  IsSemisimple (D := D) (G := G) ↔
    LieH1Vanishes (D := D) (G := G) ∧ LieH2Vanishes (D := D) (G := G)

/-- Corollary 26.4. -/
def semisimpleMomentMapExistenceStatement [CompactSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : Prop :=
  IsSemisimple (D := D) (G := G) → ψ.IsSymplectic w → ψ.IsHamiltonian w

/-- Theorem 26.5. The two maps satisfy the same normalization conditions. -/
def momentMapUniquenessStatement [CompactSpace G] [ConnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : Prop :=
  LieH1Vanishes (D := D) (G := G) → ψ.IsSymplectic w →
    ∀ μ₁ μ₂ : M → D →L[ℝ] ℝ, IsMomentMap ψ w μ₁ → IsMomentMap ψ w μ₂ → μ₁ = μ₂

end CannasHarness.Smooth

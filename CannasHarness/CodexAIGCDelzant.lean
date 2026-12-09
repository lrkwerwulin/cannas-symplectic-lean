import CannasHarness.CodexAIGCToric

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

abbrev Torus (n : ℕ) := Fin n → Circle
abbrev TorusModel (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} [ChartedSpace (TorusModel n) (Torus n)]
    [LieGroup 𝓘(ℝ, TorusModel n) ∞ (Torus n)]

/-- Express the moment map in dual coordinates for the period-one lattice. -/
def momentCoordinates {X : Type*} (μ : X → TorusModel n →L[ℝ] ℝ) : X → Fin n → ℝ :=
  fun p i ↦ μ p (EuclideanSpace.single i 1)

/-- Relate the chosen tangent coordinates of the torus to its period lattice. -/
def TorusHasStandardCoordinates (n : ℕ) [ChartedSpace (TorusModel n) (Torus n)] : Prop :=
  ∀ X : TorusModel n,
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, TorusModel n)
      (fun (t : ℝ) (i : Fin n) ↦ Circle.exp (2 * Real.pi * t * X i)) 0 (1 : ℝ) = X

/-- Theorem 28.2, well-definedness and injectivity of the classification.
An isomorphism intertwines the action of the fixed torus and the two moment maps. -/
def delzantClassificationStatement
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (DarbouxModel n) X] [ChartedSpace (DarbouxModel n) Y]
    [IsManifold 𝓘(ℝ, DarbouxModel n) ∞ X] [IsManifold 𝓘(ℝ, DarbouxModel n) ∞ Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    (ψ : SmoothAction (TorusModel n) (Torus n) (DarbouxModel n) X)
    (ψ' : SmoothAction (TorusModel n) (Torus n) (DarbouxModel n) Y)
    (w : SymplecticForm (DarbouxModel n) X) (w' : SymplecticForm (DarbouxModel n) Y)
    (μ : X → TorusModel n →L[ℝ] ℝ) (μ' : Y → TorusModel n →L[ℝ] ℝ) : Prop :=
  TorusHasStandardCoordinates n → IsSymplecticToric ψ w μ → IsSymplecticToric ψ' w' μ' →
  Delzant.IsDelzant (range (momentCoordinates μ)) ∧
    (range (momentCoordinates μ) = range (momentCoordinates μ') ↔
      ∃ e : X ≃ₘ⟮𝓘(ℝ, DarbouxModel n), 𝓘(ℝ, DarbouxModel n)⟯ Y,
        Form.pullback e w'.form = w.form ∧ (∀ p, μ' (e p) = μ p) ∧
          ∀ g p, e (ψ.action g p) = ψ'.action g (e p))

/-- Theorem 28.2, existence of a realization of every Delzant polytope. -/
def delzantRealizationStatement (Δ : Set (Fin n → ℝ)) : Prop :=
  TorusHasStandardCoordinates n → Delzant.IsDelzant Δ →
  ∃ (X : Type) (t : TopologicalSpace X),
    letI := t
    ∃ (c : ChartedSpace (DarbouxModel n) X),
      letI := c
      ∃ (_ : IsManifold 𝓘(ℝ, DarbouxModel n) ∞ X) (_ : T2Space X)
        (_ : CompactSpace X) (_ : ConnectedSpace X)
        (ψ : SmoothAction (TorusModel n) (Torus n) (DarbouxModel n) X)
        (w : SymplecticForm (DarbouxModel n) X) (μ : X → TorusModel n →L[ℝ] ℝ),
        IsSymplecticToric ψ w μ ∧ range (momentCoordinates μ) = Δ

end CannasHarness.Smooth

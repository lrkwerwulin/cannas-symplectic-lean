import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCConnections

/-! §26.1 b011–017: actual fundamental fields and scalar comoment lift
conditions. These are proof obligations, not postulated Lie structures. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch26Comoment

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual fundamental field construction from b011–012, specifying
that it has a smooth symplectic representative. -/
def fundamentalSymplecticStatement (ψ : SmoothAction D G E M)
    (w : SymplecticForm E M) : Prop :=
  ψ.IsSymplectic w →
  ∀ X : D, ∃ V : SmoothVectorField E M,
    V.atPoint = ψ.fundamental X ∧ IsSymplecticVectorField w V

/-- Exercise b013: the Lie bracket of the positive left-action generators
has the opposite sign, with the Lie bracket at the identity defined
by left-invariant vector fields. -/
def fundamentalAntiHomStatement (ψ : SmoothAction D G E M) : Prop :=
  ∀ (X Y : D) (p : M),
    VectorField.mlieBracket 𝓘(ℝ,E) (ψ.fundamental X) (ψ.fundamental Y) p =
      -(ψ.fundamental (lieBracketAtUnit (D := D) (G := G) X Y) p)

/-- A genuine linear family of smooth scalar Hamiltonians, lifting the
literal fundamental fields and satisfying the literal Poisson brackets.
With the book's conventions, no sign is inserted in the scalar bracket. -/
def IsComomentLift (ψ : SmoothAction D G E M) (w : SymplecticForm E M)
    (L : D →ₗ[ℝ] (M → ℝ)) : Prop :=
  (∀ X, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (L X)) ∧
  (∀ X p, hamiltonianVector w (L X) p = ψ.fundamental X p) ∧
  ∀ X Y, L (lieBracketAtUnit (D := D) (G := G) X Y) = poissonBracket w (L X) (L Y)

/-- The book's connected-group criterion, as a proposition to be proved.
Both sides use native operators, not a stand-in Lie diagram. -/
def comomentLiftIffHamiltonianStatement [ConnectedSpace G]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : Prop :=
  ψ.IsSymplectic w →
    (ψ.IsHamiltonian w ↔ ∃ L : D →ₗ[ℝ] (M → ℝ), IsComomentLift ψ w L)

/-- Scalar components of a genuine moment map, bundled as a real-linear
map into real-valued functions. -/
def momentComponents (μ : M → D →L[ℝ] ℝ) : D →ₗ[ℝ] (M → ℝ) where
  toFun X p := μ p X
  map_add' X Y := funext fun p => (μ p).map_add X Y
  map_smul' c X := funext fun p => (μ p).map_smul c X

omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ, D) ∞ G] in
/-- Actual smoothness and lift conditions for moment-map components.
The Poisson-bracket condition and converse are not claimed here. -/
theorem momentComponents_lifts {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ) (X : D) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (momentComponents μ X) ∧
      ∀ p, hamiltonianVector w (momentComponents μ X) p = ψ.fundamental X p := by
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ X).contMDiff.comp hμ.smooth, ?_⟩
  intro p
  apply (contractionEquiv w p).injective
  change (contractionEquiv w p) ((contractionEquiv w p).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : ![v 0] = v := by
    funext i
    fin_cases i
    rfl
  rw [← hv]
  exact hμ.hamiltonian X p (v 0)

#print axioms fundamentalSymplecticStatement
#print axioms fundamentalAntiHomStatement
#print axioms IsComomentLift
#print axioms comomentLiftIffHamiltonianStatement
#print axioms momentComponents
#print axioms momentComponents_lifts

end CannasHarness.Smooth.Ch26Comoment

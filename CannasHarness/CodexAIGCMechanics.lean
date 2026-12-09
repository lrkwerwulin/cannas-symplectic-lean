import CannasHarness.CodexAIGCHamiltonian
import CannasHarness.CodexAIGCCotangent
import CannasHarness.CodexAIGCVariation

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Pointwise space of tangent sections, on which the manifold Lie bracket is defined. -/
abbrev TangentSections (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → TangentSpace 𝓘(ℝ, E) p

/-- Corollary 18.4. The carriers are the indicated real subspaces of tangent sections,
nested and closed under the actual vector-field bracket. -/
def vectorFieldLieInclusionsStatement (w : SymplecticForm E M) : Prop :=
  ∃ A B C : Submodule ℝ (TangentSections E M),
    A ≤ B ∧ B ≤ C ∧
    (∀ X, X ∈ A ↔ ∃ (V : SmoothVectorField E M) (H : M → ℝ), V.atPoint = X ∧
      IsHamiltonianVectorField w H V) ∧
    (∀ X, X ∈ B ↔ ∃ V : SmoothVectorField E M, V.atPoint = X ∧
      IsSymplecticVectorField w V) ∧
    (∀ X, X ∈ C ↔ ∃ V : SmoothVectorField E M, V.atPoint = X) ∧
    ∀ S ∈ ({A, B, C} : Set (Submodule ℝ (TangentSections E M))),
      ∀ X ∈ S, ∀ Y ∈ S, VectorField.mlieBracket 𝓘(ℝ, E) X Y ∈ S

/-- Express a Lagrangian in the tangent coordinates obtained from a chart. -/
def lagrangianInChart (F : TangentBundle 𝓘(ℝ, E) M → ℝ)
    (c : OpenPartialHomeomorph M E) : E × E → ℝ :=
  fun xv ↦ F ⟨c.symm xv.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm xv.1 xv.2⟩

/-- The lift of a path to phase space by its fibrewise Legendre transform. -/
def legendreLift (F : TangentBundle 𝓘(ℝ, E) M → ℝ) (γ : ℝ → M) (t : ℝ) :
    CotangentBundle E M :=
  let dγ : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t
  let momentum : E →L[ℝ] ℝ := Legendre.transform (fun v : E ↦ F ⟨γ t, v⟩) (dγ 1)
  ⟨γ t, momentum⟩

/-- The fibrewise dual Hamiltonian, used on the open Legendre image. -/
def legendreHamiltonian (F : TangentBundle 𝓘(ℝ, E) M → ℝ) :
    CotangentBundle E M → ℝ :=
  fun q ↦ Legendre.dualFunction (fun v : E ↦ F ⟨q.proj, v⟩) q.snd

/-- Theorem 20.10. Uses the full stability set assumed in §20.3. Both equations
are tested on the interior of the interval.
The Hamiltonian equation is written as contraction by the lifted velocity. -/
def eulerLagrangeHamiltonStatement
    (F : TangentBundle 𝓘(ℝ, E) M → ℝ) (γ : ℝ → M) (a b : ℝ) : Prop :=
  let I := 𝓘(ℝ, E)
  let Ic := 𝓘(ℝ, CotangentModel E)
  a < b →
  ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ F →
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ →
  (∀ p : M, Legendre.HessianPositive (fun v : E ↦ F ⟨p, v⟩)) →
  (∀ p : M, Legendre.stabilitySet (fun v : E ↦ F ⟨p, v⟩) = univ) →
  ((∀ (c : OpenPartialHomeomorph M E) (s t : ℝ),
      ContMDiffOn I I ∞ c c.source → ContMDiffOn I I ∞ c.symm c.target →
      a ≤ s → t ≤ b → s < t → MapsTo γ (Icc s t) c.source →
      Variation.EulerLagrangeOn (lagrangianInChart F c) (fun τ ↦ c (γ τ)) s t) ↔
    (∀ t ∈ Ioo a b, ∀ u : CotangentModel E,
      let q := legendreLift F γ
      let dq : ℝ →L[ℝ] CotangentModel E := mfderiv 𝓘(ℝ, ℝ) Ic q t
      Form.eval₂ canonicalCotangentForm (q t) (dq 1) u =
        mfderiv Ic 𝓘(ℝ, ℝ) (legendreHamiltonian F) (q t) u))

end CannasHarness.Smooth

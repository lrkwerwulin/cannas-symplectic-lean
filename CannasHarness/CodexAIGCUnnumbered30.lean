import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.CodexAIGCNeighborhoods

/-!
# The equivariant coisotropic embedding theorem

Cannas da Silva, 2006 website revision, Lecture 30, printed p. 193,
physical PDF p. 201, footnote 19 (source block b007). The author's
2006-website-text errata add compactness of the common submanifold Z.
This is the general two-ambient statement, not the circle cylinder lemma.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E₀ E₁ F M₀ M₁ Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ, D) ∞ G] [CompactSpace G]
  [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ, E₀) ∞ M₀]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
  [TopologicalSpace Z] [T2Space Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ, F) ∞ Z]
  [CompactSpace Z]

/-- Footnote 19: the invariant symplectomorphism identifies the two
neighborhoods, extends the two embeddings, and intertwines the chosen
moment maps, assuming they agree on the compact embedded manifold. -/
def equivariantCoisotropicEmbeddingStatement
    (n k : ℕ)
    (ψ₀ : SmoothAction D G E₀ M₀) (ψ₁ : SmoothAction D G E₁ M₁)
    (ψZ : SmoothAction D G F Z)
    (S₀ : ClosedSubmanifold F Z E₀ M₀) (S₁ : ClosedSubmanifold F Z E₁ M₁)
    (w₀ : SymplecticForm E₀ M₀) (w₁ : SymplecticForm E₁ M₁)
    (μ₀ : M₀ → D →L[ℝ] ℝ) (μ₁ : M₁ → D →L[ℝ] ℝ) : Prop :=
  Module.finrank ℝ E₀ = 2 * n → Module.finrank ℝ E₁ = 2 * n →
  Module.finrank ℝ F = k → n ≤ k →
  ψ₀.IsSymplectic w₀ → IsMomentMap ψ₀ w₀ μ₀ →
  ψ₁.IsSymplectic w₁ → IsMomentMap ψ₁ w₁ μ₁ →
  IsCoisotropicSubmanifold S₀ w₀ → IsCoisotropicSubmanifold S₁ w₁ →
  (∀ (g : G) (z : Z), S₀.inclusion (ψZ.action g z) = ψ₀.action g (S₀.inclusion z)) →
  (∀ (g : G) (z : Z), S₁.inclusion (ψZ.action g z) = ψ₁.action g (S₁.inclusion z)) →
  (Form.pullback (E := F) S₀.inclusion w₀.form : Form F Z 2) =
    Form.pullback (E := F) S₁.inclusion w₁.form →
  (∀ z : Z, μ₀ (S₀.inclusion z) = μ₁ (S₁.inclusion z)) →
  ∃ e : OpenPartialHomeomorph M₀ M₁,
    range S₀.inclusion ⊆ e.source ∧ range S₁.inclusion ⊆ e.target ∧
    ContMDiffOn 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₀) ∞ e.symm e.target ∧
    (∀ z : Z, e (S₀.inclusion z) = S₁.inclusion z) ∧
    (∀ (g : G) (x : M₀), x ∈ e.source →
      ψ₀.action g x ∈ e.source ∧ e (ψ₀.action g x) = ψ₁.action g (e x)) ∧
    (∀ (g : G) (y : M₁), y ∈ e.target → ψ₁.action g y ∈ e.target) ∧
    ∀ x ∈ e.source,
      (Form.pullback (E := E₀) e w₁.form : Form E₀ M₀ 2) x = w₀.form x ∧
      μ₀ x = μ₁ (e x)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.equivariantCoisotropicEmbeddingStatement

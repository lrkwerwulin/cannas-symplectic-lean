import CannasHarness.CodexAIGCContact
import CannasHarness.CodexAIGCNeighborhoods
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Unnumbered statements in Lecture 11

Cannas da Silva, 2006 revision, §11.1, printed page 63.
These are proposition declarations specifying the original mathematical
claims, not Lean proofs of those propositions.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ContDiff Manifold

namespace CannasHarness.Smooth

variable {E M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Claim, PDF p. 71, block b004: the contact form determines a unique
smooth vector field with the two Reeb contraction identities. -/
def reebExistenceUniquenessStatement (α : Form E M 1) : Prop :=
  Form.IsContactForm α →
    ∃! R : SmoothVectorField E M, IsReebVectorField α R

/-- Claim, PDF p. 71, block b007: whenever the all-time isotopy is the
flow of the Reeb field, it pulls the contact form back to itself.
No existence of a complete flow is asserted for noncompact manifolds. -/
def reebFlowPreservesContactFormStatement (α : Form E M 1)
    (R : SmoothVectorField E M) (ρ : Isotopy E M) : Prop :=
  Form.IsContactForm α → IsReebVectorField α R → IsFlowOf ρ R →
    ∀ t : ℝ, Form.pullback (E := E) (ρ.atTime t) α = α

section StandardSphere

/-- Ambient \(\mathbb{R}^{2(n+1)}\), with all x coordinates followed by all y coordinates. -/
abbrev ReebSphereAmbient (n : ℕ) := EuclideanSpace ℝ (Fin ((2 * n + 1) + 1))

abbrev ReebUnitSphere (n : ℕ) := ↥(Metric.sphere (0 : ReebSphereAmbient n) 1)

private def reebSphereXIndex (n : ℕ) (i : Fin (n + 1)) : Fin ((2 * n + 1) + 1) :=
  ⟨i.val, by omega⟩

private def reebSphereYIndex (n : ℕ) (i : Fin (n + 1)) : Fin ((2 * n + 1) + 1) :=
  ⟨n + 1 + i.val, by omega⟩

/-- The source's ambient form σ = (1/2) ∑ (xᵢ dyᵢ − yᵢ dxᵢ). -/
def reebSphereAmbientForm (n : ℕ) : Form (ReebSphereAmbient n) (ReebSphereAmbient n) 1 :=
  fun p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ReebSphereAmbient n) ℝ (0 : Fin 1)
    ((1 / 2 : ℝ) • ∑ i : Fin (n + 1),
      ((p (reebSphereXIndex n i)) • EuclideanSpace.proj (reebSphereYIndex n i) -
        (p (reebSphereYIndex n i)) • EuclideanSpace.proj (reebSphereXIndex n i)))

/-- Claim, PDF p. 71, block b012: the pullback of σ along the actual
unit-sphere inclusion is contact. The sphere carries mathlib's
stereographic smooth structure, not an arbitrary charted-space parameter. -/
def standardSphereContactFormStatement (n : ℕ) : Prop :=
  Form.IsContactForm
    (Form.pullback (E := EuclideanSpace ℝ (Fin (2 * n + 1)))
      (fun p : ReebUnitSphere n ↦ p.val) (reebSphereAmbientForm n))

end StandardSphere

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.reebExistenceUniquenessStatement
#print axioms CannasHarness.Smooth.reebFlowPreservesContactFormStatement
#print axioms CannasHarness.Smooth.standardSphereContactFormStatement

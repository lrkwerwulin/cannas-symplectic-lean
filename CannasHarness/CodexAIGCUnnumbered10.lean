import CannasHarness.CodexAIGCContact

/-!
# A coorientation criterion for global contact forms

Cannas da Silva, Lectures on Symplectic Geometry, §10.1, printed
p. 58 (PDF p. 66), Remark, source block cannas-lsg-2006:p000066:b002.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual normal line at a point: the tangent space modulo the contact hyperplane.
Its rank-one condition is already part of `ContactStructure`. -/
abbrev ContactNormalFiber (H : ContactStructure E M) (p : M) :=
  (TangentSpace 𝓘(ℝ, E) p) ⧸ H.hyperplanes p

/-- An orientation of the normal line bundle, described by a positive ray in
each quotient fiber. Local coherence says that each point has a neighborhood
on which one smooth local defining covector takes positive values exactly on
lifts of the chosen ray. The definition does not require a global form. -/
structure ContactCoorientation (H : ContactStructure E M) where
  positive : (p : M) → Set (ContactNormalFiber H p)
  locally_positive : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ α : Form E M 1, IsDefiningFormOn H.hyperplanes α U ∧
      ∀ q ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) q,
        (H.hyperplanes q).mkQ v ∈ positive q ↔ 0 < Form.eval₁ α q v

/-- The quotient line bundle is orientable iff there is a global contact
form defining the given hyperplane distribution. The standard Hausdorff
and second-countable hypotheses on the manifold are made explicit. -/
def globalContactFormIffCoorientableStatement [T2Space M] [SecondCountableTopology M]
    (H : ContactStructure E M) : Prop :=
  (∃ α : Form E M 1, Form.IsContactForm α ∧
    IsDefiningFormOn H.hyperplanes α Set.univ) ↔ Nonempty (ContactCoorientation H)

#print axioms ContactCoorientation
#print axioms globalContactFormIffCoorientableStatement

end CannasHarness.Smooth

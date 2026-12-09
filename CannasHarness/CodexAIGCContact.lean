import CannasHarness.CodexAIGCSelectedStatements

/-!
# Contact structures and their local and dynamical statements

Cannas da Silva, Lectures 10–11. A hyperplane field is locally the
kernel of a smooth nowhere-zero covector field. Its contact condition
uses the derivative of every such local defining form.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Smoothness of the coordinate form on the part of each chart lying over U. -/
def Form.IsSmoothOn {k : ℕ} (α : Form E M k) (U : Set M) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (Form.inChart α p)
    ((chartAt E p).target ∩ (chartAt E p).symm ⁻¹' U)

/-- A choice of hyperplane in every tangent space. -/
abbrev HyperplaneField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)

/-- Nondegeneracy of an alternating form on a specified subspace. -/
def Form.IsNondegenerateOn (w : Form E M 2) (p : M)
    (S : Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)) : Prop :=
  ∀ u ∈ S, (∀ v ∈ S, Form.eval₂ w p u v = 0) → u = 0

/-- Local nonzero and smooth covector field cutting out the given hyperplanes. -/
def IsDefiningFormOn (H : HyperplaneField E M) (α : Form E M 1) (U : Set M) : Prop :=
  Form.IsSmoothOn α U ∧ ∀ p ∈ U, α p ≠ 0 ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) p, v ∈ H p ↔ Form.eval₁ α p v = 0

/-- Definition 10.2. -/
structure ContactStructure (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  hyperplanes : HyperplaneField E M
  codimension_one : ∀ p : M, Module.finrank ℝ
    ((TangentSpace 𝓘(ℝ, E) p) ⧸ hyperplanes p) = 1
  locally_defined : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ α : Form E M 1, IsDefiningFormOn hyperplanes α U
  contact : ∀ (U : Set M) (α : Form E M 1), IsOpen U → IsDefiningFormOn hyperplanes α U →
    ∀ p ∈ U, Form.IsNondegenerateOn (Form.exteriorDerivative α) p (hyperplanes p)

/-- The global contact-form condition, using its kernel at each point. -/
def Form.IsContactForm (α : Form E M 1) : Prop :=
  Form.IsSmooth α ∧ ∀ p : M, α p ≠ 0 ∧
    ∀ u : TangentSpace 𝓘(ℝ, E) p, Form.eval₁ α p u = 0 →
      (∀ v : TangentSpace 𝓘(ℝ, E) p, Form.eval₁ α p v = 0 →
        Form.eval₂ (Form.exteriorDerivative α) p u v = 0) → u = 0

/-- Theorem 10.4: the contact hyperplanes are locally the kernel of
`dz + ∑ xᵢ dyᵢ` in centered coordinates. -/
def contactDarbouxStatement {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (DarbouxModel n × ℝ) X] [IsManifold 𝓘(ℝ, DarbouxModel n × ℝ) ∞ X]
    (H : ContactStructure (DarbouxModel n × ℝ) X) : Prop :=
  let I := 𝓘(ℝ, DarbouxModel n × ℝ)
  ∀ p : X, ∃ e : OpenPartialHomeomorph X (DarbouxModel n × ℝ),
    p ∈ e.source ∧ e p = 0 ∧ ContMDiffOn I I ∞ e e.source ∧
    ContMDiffOn I I ∞ e.symm e.target ∧
    ∀ x ∈ e.source, ∀ v : TangentSpace I x,
      let de := mfderiv I I e x v
      v ∈ H.hyperplanes x ↔ de.2 + ∑ i : Fin n, (e x).1.1 i * de.1.2 i = 0

/-- Theorem 10.5 (Gray stability). -/
def grayStabilityStatement [CompactSpace M] (α : ℝ → Form E M 1) : Prop :=
  Form.IsSmoothFamily α timeInterval → (∀ t ∈ timeInterval, Form.IsContactForm (α t)) →
    ∃ ρ : Isotopy E M, ∀ t ∈ timeInterval, ∀ (p : M) (v : TangentSpace 𝓘(ℝ, E) p),
      Form.eval₁ (α 0) p v = 0 ↔
        Form.eval₁ (α t) (ρ.atTime t p)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ρ.atTime t) p v) = 0

/-- Definition 11.1 (preservation of the hyperplanes). -/
def IsContactomorphism (H : ContactStructure E M) (f : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    Prop :=
  ∀ p : M, (H.hyperplanes p).map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p).toLinearMap =
    H.hyperplanes (f p)

/-- The equations defining the Reeb vector field in §11.1. -/
def IsReebVectorField (α : Form E M 1) (R : SmoothVectorField E M) : Prop :=
  ∀ p : M, Form.eval₁ α p (R.atPoint p) = 1 ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) p, Form.eval₂ (Form.exteriorDerivative α) p (R.atPoint p) v = 0

local instance contactProductCharts : ChartedSpace (E × ℝ) (M × ℝ) := by
  change ChartedSpace (ModelProd E ℝ) (M × ℝ)
  infer_instance

/-- Proposition 11.2 (symplectization). -/
def symplectizationStatement (α : Form E M 1) : Prop :=
  Form.IsContactForm α →
    let β : Form (E × ℝ) (M × ℝ) 1 := fun p ↦
      Real.exp p.2 • (Form.pullback (E := E × ℝ) (fun q : M × ℝ ↦ q.1) α) p
    Form.IsSymplectic (Form.exteriorDerivative β)

end CannasHarness.Smooth

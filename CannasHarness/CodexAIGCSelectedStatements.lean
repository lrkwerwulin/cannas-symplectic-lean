import CannasHarness.CodexAIGCChapter01Manifold
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Selected statements for smooth symplectic manifolds

Source: Cannas da Silva, January 2006. The statement definitions encode
the source types. A proposition-valued definition carries no proof of
the proposition. The statement index records the printed and PDF pages.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold Topology
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- Definition 3.1: the derivative of a smooth immersion is injective at all points. -/
def IsImmersion (i : N → M) : Prop :=
  ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i ∧
    ∀ p : N, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i p)

/-- Definition 3.1: a smooth immersion which is a homeomorphism onto its image. -/
def IsSmoothEmbedding (i : N → M) : Prop :=
  IsImmersion (E := E) (F := F) i ∧ Topology.IsEmbedding i

/-- Definition 3.1: a proper injective immersion. -/
def IsClosedSmoothEmbedding (i : N → M) : Prop :=
  IsImmersion (E := E) (F := F) i ∧ Function.Injective i ∧ ∀ K : Set M, IsCompact K → IsCompact (i ⁻¹' K)

/-- Definition 3.2: a smooth manifold with a specified closed embedding into the ambient one. -/
structure ClosedSubmanifold (F N E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] where
  inclusion : N → M
  closedEmbedding : IsClosedSmoothEmbedding (E := E) (F := F) inclusion

/-- Definition 3.3, expressed by the equivalent pullback and dimension criteria in the book. -/
def IsLagrangianSubmanifold (w : SymplecticForm E M) (S : ClosedSubmanifold F N E M) : Prop :=
  (w.form.pullback S.inclusion : Form F N 2) = 0 ∧
    2 * Module.finrank ℝ F = Module.finrank ℝ E

/-- Definition 3.5: covectors on the ambient tangent space which annihilate the embedded tangent space. -/
def conormalSpace (S : ClosedSubmanifold F N E M) (p : N) :
    Submodule ℝ (Module.Dual ℝ (TangentSpace 𝓘(ℝ, E) (S.inclusion p))) :=
  LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p).toLinearMap
    |>.dualAnnihilator

/-- Definition 7.1: two forms on one manifold are related by a symplectomorphism. -/
def Symplectomorphic (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∃ φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsSymplectomorphism w₀ w₁ φ

/-- A smooth family of diffeomorphisms starting at the identity. -/
structure Isotopy (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] where
  atTime : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
  starts : ∀ p : M, atTime 0 p = p
  smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
    (fun pt : M × ℝ ↦ atTime pt.2 pt.1)

/-- Definition 7.1: the endpoint of an isotopy pulls back the second form to the first. -/
def StronglyIsotopic (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∃ ρ : Isotopy E M, IsSymplectomorphism w₀ w₁ (ρ.atTime 1)

variable {k : ℕ}

/-- Equality to the exterior derivative in coordinates. -/
def Form.IsExteriorDerivative (β : Form E M (k + 1)) (α : Form E M k) : Prop :=
  ∀ (p : M) (y : E), y ∈ (chartAt E p).target →
    β.inChart p y = extDerivWithin (α.inChart p) (chartAt E p).target y

/-- Equality of de Rham classes for closed forms, expressed by exactness of the difference. -/
def Form.Cohomologous (w η : Form E M (k + 1)) : Prop :=
  ∃ α : Form E M k, α.IsSmooth ∧ Form.IsExteriorDerivative (w - η) α

/-- A family whose coordinates vary jointly smoothly on the indicated parameter interval. -/
def Form.IsSmoothFamily (w : ℝ → Form E M k) (s : Set ℝ) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (fun ty : ℝ × E ↦ (w ty.1).inChart p ty.2)
    (s ×ˢ (chartAt E p).target)

def timeInterval : Set ℝ := Icc 0 1

/-- Definition 7.1: a smooth family of symplectic forms joining the two endpoints. -/
def DeformationEquivalent (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∃ w : ℝ → Form E M 2,
    w 0 = w₀.form ∧ w 1 = w₁.form ∧ Form.IsSmoothFamily w timeInterval ∧
      ∀ t ∈ timeInterval, (w t).IsSymplectic

/-- Definition 7.1: a smooth family with constant de Rham class. -/
def FormsIsotopic (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∃ w : ℝ → Form E M 2,
    w 0 = w₀.form ∧ w 1 = w₁.form ∧ Form.IsSmoothFamily w timeInterval ∧
      ∀ t ∈ timeInterval, (w t).IsSymplectic ∧ Form.Cohomologous (k := 1) (w t) w₀.form

/-- Theorem 7.2 (Moser I). -/
def moserLinearStatement [CompactSpace M] (w₀ w₁ : SymplecticForm E M) : Prop :=
  let w : ℝ → Form E M 2 := fun t ↦ (1 - t) • w₀.form + t • w₁.form
  Form.Cohomologous (k := 1) w₀.form w₁.form →
    (∀ t ∈ timeInterval, (w t).IsSymplectic) →
      ∃ ρ : Isotopy E M, ∀ t ∈ timeInterval, (w t).pullback (ρ.atTime t) = w₀.form

/-- Theorem 7.3 (Moser II). -/
def moserFamilyStatement [CompactSpace M] (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∀ w : ℝ → Form E M 2,
    w 0 = w₀.form → w 1 = w₁.form → Form.IsSmoothFamily w timeInterval →
    (∀ t ∈ timeInterval, (w t).IsSymplectic ∧ Form.Cohomologous (k := 1) (w t) w₀.form) →
      ∃ ρ : Isotopy E M, ∀ t ∈ timeInterval, (w t).pullback (ρ.atTime t) = w₀.form

/-- A positive inner product, with the metric data expressed as a continuous bilinear form. -/
structure PositiveInnerProduct (V : Type*) [AddCommGroup V] [Module ℝ V] where
  bilinear : LinearMap.BilinForm ℝ V
  symmetric : ∀ u v, bilinear u v = bilinear v u
  positive : ∀ u, u ≠ 0 → 0 < bilinear u u

/-- A smooth vector field, given by smoothness of its section of `TM`. -/
structure SmoothVectorField (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  atPoint : (p : M) → TangentSpace 𝓘(ℝ, E) p
  smooth : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
    (fun p ↦ (⟨p, atPoint p⟩ : TangentBundle 𝓘(ℝ, E) M))

/-- Definition 4.1: a positive inner product in every tangent space. -/
abbrev RiemannianMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  (p : M) → PositiveInnerProduct (TangentSpace 𝓘(ℝ, E) p)

/-- Smoothness test from Definition 4.1. -/
def RiemannianMetric.IsSmooth (g : RiemannianMetric E M) : Prop :=
  ∀ X : SmoothVectorField E M,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun p : M ↦ (g p).bilinear (X.atPoint p) (X.atPoint p))

/-- Definition 4.2. The manifold and its smooth structure are parameters. -/
structure SmoothRiemannianMetric (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  metric : RiemannianMetric E M
  smooth : metric.IsSmooth

/-- Definition 10.1: a point with a tangent hyperplane. -/
structure ContactElement (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] where
  point : M
  hyperplane : Submodule ℝ (TangentSpace 𝓘(ℝ, E) point)
  codimension_one : Module.finrank ℝ ((TangentSpace 𝓘(ℝ, E) point) ⧸ hyperplane) = 1

/-- Definition 18.1, with the sign convention `ι_X w = dH`. -/
def IsHamiltonianVectorField (w : SymplecticForm E M) (H : M → ℝ)
    (X : SmoothVectorField E M) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H ∧
    ∀ p : M, ∀ v : TangentSpace 𝓘(ℝ, E) p,
      w.form.eval₂ p (X.atPoint p) v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p v

/-- Definition 18.8. The manifold and its smooth structure are parameters. -/
structure HamiltonianSystem (E M : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] where
  symplectic : SymplecticForm E M
  hamiltonian : M → ℝ
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ hamiltonian

/-- Definition 18.7. The bilinear bracket is alternating, satisfies Jacobi,
and acts as a derivation in its second argument. -/
structure IsPoissonBracket {A : Type*} [CommRing A] [Algebra ℝ A]
    (bracket : A →ₗ[ℝ] A →ₗ[ℝ] A) : Prop where
  alternating : ∀ f : A, bracket f f = 0
  jacobi : ∀ f g h : A, bracket f (bracket g h) +
    bracket g (bracket h f) + bracket h (bracket f g) = 0
  leibniz : ∀ f g h : A, bracket f (g * h) = bracket f g * h + g * bracket f h

section GroupActions

variable {D G : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]

/-- Definition 21.2 is provided by mathlib's smooth multiplication and inversion typeclass. -/
abbrev IsLieGroup := LieGroup 𝓘(ℝ, D) ∞ G

/-- Definition 21.3: a group homomorphism into the group of invertible linear maps. -/
abbrev Representation (G V : Type*) [Group G] [AddCommGroup V] [Module ℝ V] :=
  G →* (V ≃ₗ[ℝ] V)

/-- Definition 21.4: a jointly smooth action by diffeomorphisms. -/
structure SmoothAction (D G E M : Type*)
    [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] where
  action : G → M → M
  one : ∀ p, action 1 p = p
  mul : ∀ g h p, action (g * h) p = action g (action h p)
  smooth : ContMDiff (𝓘(ℝ, D).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun gp : G × M ↦ action gp.1 gp.2)

/-- Definition 21.5: all group elements preserve the symplectic form. -/
def SmoothAction.IsSymplectic (ψ : SmoothAction D G E M) (w : SymplecticForm E M) : Prop :=
  ∀ g : G, w.form.pullback (ψ.action g) = w.form

/-- Definition 22.2: the orbit of a point. -/
def SmoothAction.orbit (ψ : SmoothAction D G E M) (p : M) : Set M :=
  range (fun g ↦ ψ.action g p)

/-- Definition 22.2: the stabilizer subgroup. -/
def SmoothAction.stabilizer (ψ : SmoothAction D G E M) (p : M) : Subgroup G where
  carrier := {g | ψ.action g p = p}
  one_mem' := ψ.one p
  mul_mem' := by
    intro a b ha hb
    change ψ.action a p = p at ha
    change ψ.action b p = p at hb
    change ψ.action (a * b) p = p
    rw [ψ.mul, hb, ha]
  inv_mem' := by
    intro a ha
    change ψ.action a p = p at ha
    change ψ.action a⁻¹ p = p
    calc
      ψ.action a⁻¹ p = ψ.action a⁻¹ (ψ.action a p) := congrArg _ ha.symm
      _ = ψ.action (a⁻¹ * a) p := (ψ.mul a⁻¹ a p).symm
      _ = p := by rw [inv_mul_cancel, ψ.one]

/-- Definition 22.3: exactly one orbit. -/
def SmoothAction.IsTransitive (ψ : SmoothAction D G E M) : Prop :=
  Nonempty M ∧ ∀ p q : M, q ∈ ψ.orbit p

/-- Definition 22.3: every stabilizer is trivial. -/
def SmoothAction.IsFree (ψ : SmoothAction D G E M) : Prop :=
  ∀ p : M, ψ.stabilizer p = ⊥

/-- Definition 22.3: each stabilizer has discrete subspace topology. -/
def SmoothAction.IsLocallyFree (ψ : SmoothAction D G E M) : Prop :=
  ∀ p : M, DiscreteTopology ↥(ψ.stabilizer p)

end GroupActions
end CannasHarness.Smooth

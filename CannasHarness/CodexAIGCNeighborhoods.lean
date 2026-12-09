import CannasHarness.CodexAIGCSelectedStatements
import CannasHarness.Expansion3000.Orthogonal
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Neighborhood theorems and convergence

Cannas da Silva, §§7.3, 8.2–8.3, 9.2. A relative local
symplectomorphism is an open partial diffeomorphism fixing the
embedded submanifold pointwise.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

/-- The conclusion shared by the relative neighborhood theorems. -/
def LocallySymplectomorphicRelative (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  ∃ e : OpenPartialHomeomorph M M,
    range S.inclusion ⊆ e.source ∩ e.target ∧
    (∀ p : N, e (S.inclusion p) = S.inclusion p) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target ∧
    ∀ p ∈ e.source, (Form.pullback (E := E) e w₁.form : Form E M 2) p = w₀.form p

/-- Theorem 7.4. Here equality along the submanifold is on the full ambient
tangent spaces at its points. -/
def moserRelativeStatement [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  (∀ p : N, w₀.form (S.inclusion p) = w₁.form (S.inclusion p)) →
  LocallySymplectomorphicRelative S w₀ w₁

/-- Theorem 8.4 (Weinstein's relative Lagrangian neighborhood theorem). -/
def weinsteinRelativeLagrangianStatement [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  IsLagrangianSubmanifold w₀ S → IsLagrangianSubmanifold w₁ S →
    LocallySymplectomorphicRelative S w₀ w₁

/-- The symplectic orthogonal of the tangent image lies in the tangent image. -/
def IsCoisotropicSubmanifold (S : ClosedSubmanifold F N E M) (w : SymplecticForm E M) : Prop :=
  ∀ p : N, let tangent := LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) S.inclusion p).toLinearMap
    ∀ u : TangentSpace 𝓘(ℝ, E) (S.inclusion p),
      (∀ v ∈ tangent, Form.eval₂ w.form (S.inclusion p) u v = 0) → u ∈ tangent

/-- Theorem 8.6 with compactness of X from the author's errata. -/
def coisotropicNeighborhoodStatement [CompactSpace N] (S : ClosedSubmanifold F N E M)
    (w₀ w₁ : SymplecticForm E M) : Prop :=
  IsCoisotropicSubmanifold S w₀ → IsCoisotropicSubmanifold S w₁ →
    (Form.pullback (E := F) S.inclusion w₀.form : Form F N 2) =
      Form.pullback (E := F) S.inclusion w₁.form →
    LocallySymplectomorphicRelative S w₀ w₁

/-- Definition 6.2: a global flow is an isotopy whose point trajectories
solve the autonomous vector-field equation. -/
def IsFlowOf (ρ : Isotopy E M) (X : SmoothVectorField E M) : Prop :=
  ∀ p : M, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ ρ.atTime t p) X.atPoint

/-- Definition 9.4: uniform convergence on each compact subset of the domain. -/
def ConvergesC0 {A B : Type*} [TopologicalSpace A] [UniformSpace B]
    (f : ℕ → A → B) (limit : A → B) : Prop :=
  ∀ K : Set A, IsCompact K → TendstoUniformlyOn f limit Filter.atTop K

/-- Definition 9.5. The compatible uniform structures of the range and
its tangent bundle give the compact-uniform convergence criteria. -/
def ConvergesC1 (uN : UniformSpace N) (uTN : UniformSpace (TangentBundle 𝓘(ℝ, F) N))
    (f : ℕ → M → N) (limit : M → N) : Prop :=
  uN.toTopologicalSpace = (inferInstance : TopologicalSpace N) →
  uTN.toTopologicalSpace = (inferInstance : TopologicalSpace (TangentBundle 𝓘(ℝ, F) N)) →
  (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 (f i)) →
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 limit →
  (letI : UniformSpace N := uN
   letI : UniformSpace (TangentBundle 𝓘(ℝ, F) N) := uTN
   ConvergesC0 f limit ∧
   ConvergesC0 (fun i ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) (f i))
     (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) limit))

end CannasHarness.Smooth

namespace CannasHarness.Book

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The complement selected by the canonical linear correction A. -/
def correctedComplement (U W : Submodule ℝ V) (A : W →ₗ[ℝ] U) : Submodule ℝ V :=
  LinearMap.range (W.subtype + U.subtype.comp A)

/-- The canonical equation for A, using the pairing U × W from §8.2. -/
def IsLagrangianCorrection (Ω : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V)
    (A : W →ₗ[ℝ] U) : Prop :=
  ∀ w x : W, Ω (A w : V) (x : V) = -(1 / 2 : ℝ) * Ω (w : V) (x : V)

/-- Proposition 8.2, including the canonical choice specified in its proof. -/
def lagrangianComplementStatement (Ω : LinearMap.BilinForm ℝ V)
    (U W : Submodule ℝ V) : Prop :=
  Ω.IsAlt → Ω.Nondegenerate → Linear.IsLagrangian Ω U → IsCompl U W →
    ∃! A : W →ₗ[ℝ] U, IsLagrangianCorrection Ω U W A ∧
      IsCompl U (correctedComplement U W A) ∧ Linear.IsLagrangian Ω (correctedComplement U W A)

/-- Proposition 8.3. The two corrected complements specify the canonical
identification through their pairings with U. -/
def relativeLinearSymplectomorphismStatement (Ω₀ Ω₁ : LinearMap.BilinForm ℝ V)
    (U W : Submodule ℝ V) : Prop :=
  Ω₀.IsAlt → Ω₁.IsAlt → Ω₀.Nondegenerate → Ω₁.Nondegenerate →
  Linear.IsLagrangian Ω₀ U → Linear.IsLagrangian Ω₁ U → IsCompl U W →
    ∃ A₀ A₁ : W →ₗ[ℝ] U,
      IsLagrangianCorrection Ω₀ U W A₀ ∧ IsLagrangianCorrection Ω₁ U W A₁ ∧
      ∃! L : V ≃ₗ[ℝ] V,
        (∀ u ∈ U, L u = u) ∧ (∀ x y : V, Ω₁ (L x) (L y) = Ω₀ x y) ∧
        (correctedComplement U W A₀).map L.toLinearMap = correctedComplement U W A₁

end CannasHarness.Book

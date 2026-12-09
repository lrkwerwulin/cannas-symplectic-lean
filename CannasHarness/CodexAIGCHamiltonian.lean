import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hamiltonian vector fields and the Poisson bracket

The bracket uses the actual inverse of contraction with the symplectic
form at each point. The algebraic construction below proves that this
inverse exists before it is used in statement definitions.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Left contraction of the two-form by a tangent vector. -/
def Form.contract (w : Form E M 2) (X : (p : M) → TangentSpace 𝓘(ℝ, E) p) :
    Form E M 1 :=
  fun p ↦ (show E [⋀^Fin 2]→L[ℝ] ℝ from w p).curryLeft (X p)

/-- Definition 18.2, using its equivalent closed-contraction criterion in §18.1. -/
def IsSymplecticVectorField (w : SymplecticForm E M) (X : SmoothVectorField E M) : Prop :=
  Form.IsClosed (Form.contract w.form X.atPoint)

private def contractionAt (w : SymplecticForm E M) (p : M) :
    E →ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ :=
  (show E [⋀^Fin 2]→L[ℝ] ℝ from w.form p).curryLeft.toLinearMap

private theorem contractionAt_injective (w : SymplecticForm E M) (p : M) :
    Function.Injective (contractionAt w p) := by
  intro x y hxy
  have hz : contractionAt w p (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have hrad : ∀ v : TangentSpace 𝓘(ℝ, E) p, Form.eval₂ w.form p (x - y) v = 0 := by
    intro v
    change contractionAt w p (x - y) ![v] = 0
    rw [hz]
    rfl
  exact sub_eq_zero.mp (w.isSymplectic.2.2 p (x - y) hrad)

private def oneFormAsDual : Module.Dual ℝ E ≃ₗ[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap.trans
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toLinearEquiv

/-- Pointwise nondegeneracy identifies tangent vectors with covectors. -/
def contractionEquiv (w : SymplecticForm E M) (p : M) :
    E ≃ₗ[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := by
  let e := oneFormAsDual (E := E)
  letI : FiniteDimensional ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E [⋀^Fin 1]→L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans e.finrank_eq
  exact (contractionAt w p).linearEquivOfInjective (contractionAt_injective w p) hdim

/-- The canonical pointwise solution of `ι_X ω = dH`. -/
def hamiltonianVector (w : SymplecticForm E M) (H : M → ℝ) (p : M) :
    TangentSpace 𝓘(ℝ, E) p :=
  (contractionEquiv w p).symm
    (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) H p))

/-- Definition 18.5: `{f,g}(p) = ωₚ(X_f(p), X_g(p))`. -/
def poissonBracket (w : SymplecticForm E M) (f g : M → ℝ) : M → ℝ :=
  fun p ↦ Form.eval₂ w.form p (hamiltonianVector w f p) (hamiltonianVector w g p)

/-- Proposition 18.3. -/
def bracketHamiltonianStatement (w : SymplecticForm E M) (X Y : SmoothVectorField E M) : Prop :=
  IsSymplecticVectorField w X → IsSymplecticVectorField w Y →
    ∃ Z : SmoothVectorField E M,
      (∀ p, Z.atPoint p = VectorField.mlieBracket 𝓘(ℝ, E) X.atPoint Y.atPoint p) ∧
      IsHamiltonianVectorField w (fun p ↦ Form.eval₂ w.form p (Y.atPoint p) (X.atPoint p)) Z

/-- Theorem 18.6 (Jacobi identity). -/
def poissonJacobiStatement (w : SymplecticForm E M) : Prop :=
  ∀ f g h : M → ℝ,
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ h →
    ∀ p : M, let b := poissonBracket w
      b f (b g h) p + b g (b h f) p + b h (b f g) p = 0

/-- Theorem 18.9 (conserved functions and integral curves). -/
def integralOfMotionStatement (w : SymplecticForm E M) (H f : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (poissonBracket w f H = 0 ↔
      ∀ (γ : ℝ → M) (a b : ℝ),
        IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ (hamiltonianVector w H) (Icc a b) →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, f (γ s) = f (γ t))

/-- Definition 18.10: a half-dimensional involutive family of integrals, with the
differentials independent on an open dense set and the first function equal to H. -/
def HamiltonianSystem.IsCompletelyIntegrable (S : HamiltonianSystem E M) : Prop :=
  ∃ (n : ℕ) (first : Fin n) (f : Fin n → M → ℝ),
    first.val = 0 ∧ 2 * n = Module.finrank ℝ E ∧ f first = S.hamiltonian ∧
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
    (∀ i, poissonBracket S.symplectic (f i) S.hamiltonian = 0) ∧
    (∀ i j, poissonBracket S.symplectic (f i) (f j) = 0) ∧
    ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
      LinearIndependent ℝ (fun i ↦ (show E →ₗ[ℝ] ℝ from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) p).toLinearMap))

end CannasHarness.Smooth

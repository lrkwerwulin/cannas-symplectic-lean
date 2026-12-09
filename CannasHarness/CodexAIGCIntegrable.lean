import CannasHarness.CodexAIGCHamiltonian
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ}

abbrev IntegralCoordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The listed first integrals of a completely integrable system, in their given order. -/
def IsIntegrableFamily (S : HamiltonianSystem E M) (f : Fin n → M → ℝ) : Prop :=
  (∃ i : Fin n, i.val = 0 ∧ f i = S.hamiltonian) ∧
  2 * n = Module.finrank ℝ E ∧
  (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i)) ∧
  (∀ i j, poissonBracket S.symplectic (f i) (f j) = 0) ∧
  ∃ U : Set M, IsOpen U ∧ Dense U ∧ ∀ p ∈ U,
    LinearIndependent ℝ (fun i ↦
      (show E →ₗ[ℝ] ℝ from (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f i) p).toLinearMap))

/-- The joint level set of the listed integrals, with its subspace topology. -/
def integralLevel (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Set M :=
  {p | ∀ i : Fin n, f i p = c i}

/-- Regularity of the value of the assembled map of integrals. -/
def IsRegularIntegralValue (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Prop :=
  ∀ p ∈ integralLevel f c,
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, IntegralCoordinates n)
      (fun q : M ↦ WithLp.toLp 2 (fun i : Fin n ↦ f i q)) p)

/-- The Hamiltonian trajectory with the given initial point extends to all real times. -/
def IntegralFlowCompleteAt (w : SymplecticForm E M) (f : M → ℝ) (p : M) : Prop :=
  ∃ γ : ℝ → M, γ 0 = p ∧ IsMIntegralCurve (I := 𝓘(ℝ, E)) γ (hamiltonianVector w f)

abbrev CylinderOfAngles (n k : ℕ) := IntegralCoordinates (n - k) × (Fin k → Circle)

/-- Translation in the Euclidean directions and rotation in the period-one directions. -/
def translateAngles {k : ℕ}
    (v : IntegralCoordinates (n - k) × IntegralCoordinates k) (y : CylinderOfAngles n k) :
    CylinderOfAngles n k :=
  (y.1 + v.1, fun j ↦ Circle.exp (2 * Real.pi * v.2 j) * y.2 j)

/-- The actual joint flows act by translations in the indicated product coordinates.
The linear change identifies the flows of the given Hamiltonians with the coordinate
directions of the additive acting group. -/
def HasLinearFlowCoordinates (w : SymplecticForm E M) (f : Fin n → M → ℝ)
    (A : Set M) : Prop :=
  ∃ (k : ℕ) (e : A ≃ₜ CylinderOfAngles n k)
    (L : IntegralCoordinates n ≃ₗ[ℝ] (IntegralCoordinates (n - k) × IntegralCoordinates k)),
    k ≤ n ∧
    (∀ q : A, ContMDiff 𝓘(ℝ, IntegralCoordinates n) 𝓘(ℝ, E) ∞
      (fun v : IntegralCoordinates n ↦
        (e.symm (translateAngles (L v) (e q)) : M))) ∧
    ∀ (i : Fin n) (q : A),
      IsMIntegralCurve (I := 𝓘(ℝ, E))
        (fun t : ℝ ↦ (e.symm (translateAngles (L (EuclideanSpace.single i t)) (e q)) : M))
        (hamiltonianVector w (f i))

/-- Lemma 18.11, including the identification of each component with ℝⁿ⁻ᵏ × Tᵏ. -/
def regularLevelHomogeneousStatement (S : HamiltonianSystem E M)
    (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Prop :=
  IsIntegrableFamily S f → IsRegularIntegralValue (E := E) f c →
  (∀ q ∈ integralLevel f c, ∀ i, IntegralFlowCompleteAt S.symplectic (f i) q) →
  ∀ p ∈ integralLevel f c,
    HasLinearFlowCoordinates S.symplectic f (connectedComponentIn (integralLevel f c) p)

/-- Local action-angle charts, with the action functions first in the Darboux pair.
Their Poisson brackets with the original integrals vanish, and on the component
the angular velocities are constant in these coordinates. -/
def HasActionAngleCharts (w : SymplecticForm E M) (f : Fin n → M → ℝ) (A : Set M) : Prop :=
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, DarbouxModel n)
  ∀ p ∈ A, ∃ (e : OpenPartialHomeomorph M (DarbouxModel n))
    (velocity : Fin n → IntegralCoordinates n),
    p ∈ e.source ∧ ContMDiffOn I J ∞ e e.source ∧ ContMDiffOn J I ∞ e.symm e.target ∧
    (∀ q ∈ e.source, ∀ u v : E,
      let de : E →L[ℝ] DarbouxModel n := mfderiv I J e q
      Form.eval₂ w.form q u v = standardFormValue (de u) (de v)) ∧
    (∀ q ∈ e.source, ∀ i j : Fin n,
      poissonBracket w (fun x ↦ (e x).1 j) (f i) q = 0) ∧
    ∀ q ∈ A ∩ e.source, ∀ i : Fin n,
      let de : E →L[ℝ] DarbouxModel n := mfderiv I J e q
      (de (hamiltonianVector w (f i) q)).2 = velocity i

/-- Theorem 18.12, including the Lagrangian level, complete-flow coordinates
and local Darboux action-angle charts. -/
def arnoldLiouvilleStatement [T2Space M] (S : HamiltonianSystem E M)
    (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Prop :=
  IsIntegrableFamily S f → IsRegularIntegralValue (E := E) f c →
  (∃ a : ChartedSpace (IntegralCoordinates n) (integralLevel f c),
    letI := a
    ∃ (_ : IsManifold 𝓘(ℝ, IntegralCoordinates n) ∞ (integralLevel f c))
      (L : ClosedSubmanifold (IntegralCoordinates n) (integralLevel f c) E M),
      L.inclusion = Subtype.val ∧ IsLagrangianSubmanifold S.symplectic L) ∧
  ∀ p ∈ integralLevel f c,
    (∀ i, IntegralFlowCompleteAt S.symplectic (f i) p) →
    let A := connectedComponentIn (integralLevel f c) p
    HasLinearFlowCoordinates S.symplectic f A ∧ HasActionAngleCharts S.symplectic f A

end CannasHarness.Smooth

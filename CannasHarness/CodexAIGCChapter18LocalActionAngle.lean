import CannasHarness.CodexAIGCIntegrable

/-! Theorem 18.12(b), PDF119:b001, following PDF118:b012:
local Darboux action-angle charts at the regular level, without the
completeness condition used in the separate global clause (a). -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {n : ℕ}

/-- The local conclusion uses actual native open partial homeomorphisms,
smooth in both directions. In each chart the ordered action/angle pair
has the standard Darboux form; each action component is a first integral
of every listed Hamiltonian, and the angular velocities are constant
on the displayed part of the regular fiber. No global flow or orbit
coordinate hypothesis is supplied. This is a proposition target. -/
def arnoldLiouvilleLocalActionAngleStatement
    (S : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Prop :=
  IsIntegrableFamily S f → IsRegularIntegralValue (E := E) f c →
    HasActionAngleCharts S.symplectic f (integralLevel f c)

/-- The joint integral map in the coordinates of the actual regular-value
hypothesis. -/
def jointIntegralMap (f : Fin n → M → ℝ) (x : M) : IntegralCoordinates n :=
  WithLp.toLp 2 (fun i : Fin n => f i x)

/-- Precise accompanying local fibration target (PDF119:b003).
The action components of the actual Darboux chart factor through an
actual local smooth change of coordinates on the integral-value space.
This is separate from the numbered target and not a proof of it. -/
def arnoldLiouvilleLocalActionBaseStatement
    (S : HamiltonianSystem E M) (f : Fin n → M → ℝ) (c : IntegralCoordinates n) : Prop :=
  IsIntegrableFamily S f → IsRegularIntegralValue (E := E) f c →
    ∀ p ∈ integralLevel f c,
      ∃ (e : OpenPartialHomeomorph M (DarbouxModel n))
        (b : OpenPartialHomeomorph (IntegralCoordinates n) (IntegralCoordinates n)),
        p ∈ e.source ∧ c ∈ b.source ∧
        ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,DarbouxModel n) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ,DarbouxModel n) 𝓘(ℝ,E) ∞ e.symm e.target ∧
        ContMDiffOn 𝓘(ℝ,IntegralCoordinates n) 𝓘(ℝ,IntegralCoordinates n) ∞ b b.source ∧
        ContMDiffOn 𝓘(ℝ,IntegralCoordinates n) 𝓘(ℝ,IntegralCoordinates n) ∞ b.symm b.target ∧
        (∀ x ∈ e.source, jointIntegralMap f x ∈ b.source ∧ (e x).1 = b (jointIntegralMap f x)) ∧
        ∀ x ∈ e.source, ∀ u v : E,
          let de := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,DarbouxModel n) e x
          Form.eval₂ S.symplectic.form x u v = standardFormValue (de u) (de v)

#print axioms arnoldLiouvilleLocalActionAngleStatement
#print axioms arnoldLiouvilleLocalActionBaseStatement
end CannasHarness.Smooth

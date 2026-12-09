import CannasHarness.CodexAIGCChapter30ReducedVolumePolynomial
import CannasHarness.CodexAIGCUnnumbered17KahlerPointwise
import CannasHarness.CodexAIGCUnnumbered17

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17KahlerPower

open Ch17KahlerPointwise Ch30ReducedVolume

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (RealCoordinates (2*d)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*d)) ∞ M]

/-- The actual unnormalized iterated real wedge power, then complexified.
Only its degree is transported from 2ℓ to ℓ+ℓ. -/
def kahlerPowerRepresentative (w : SymplecticForm (RealCoordinates (2*d)) M)
    (l : ℕ) : ComplexForm (RealCoordinates (2*d)) M (l+l) := by
  let b : Module.Basis (Fin (2*d)) ℝ (RealCoordinates (2*d)) := (EuclideanSpace.basisFun (Fin (2*d)) ℝ).toBasis
  let power := smoothTwoFormPower b ⟨w.form,w.isSymplectic.1⟩ l
  exact (Nat.two_mul l) ▸ complexifyForm power.val

/-- Class map into the existing actual Dolbeault submodule quotient. -/
def dolbeaultClassOfCocycle (J : AlmostComplexStructure (RealCoordinates (2*d)) M)
    (l : ℕ) (a : dolbeaultCocycles J l l) : DolbeaultCohomology J l l :=
  Submodule.Quotient.mk a

/-- Cannas §17.2(4), PDF p108 b012. This says that the specific class
[ω^ℓ], not just a Hodge number or some class, is nonzero. Smoothness, pure
bidegree and ∂̄-closedness are conclusions, not hypotheses. Statement only. -/
def compactKahlerPowerDolbeaultClassNonzeroStatement
    [Nonempty M] [CompactSpace M]
    (J : AlmostComplexStructure (RealCoordinates (2*d)) M)
    (w : SymplecticForm (RealCoordinates (2*d)) M) : Prop :=
  IsKahler J w → ∀ l ≤ d,
    let a := kahlerPowerRepresentative w l
    a.IsSmooth ∧ ComplexForm.HasBidegree J l l a ∧
      IsDelBar (r := l) (s := l) J a 0 ∧
      ∃ h : a ∈ dolbeaultCocycles J l l,
        dolbeaultClassOfCocycle J l ⟨a,h⟩ ≠ 0

#print axioms kahlerPowerRepresentative
#print axioms dolbeaultClassOfCocycle
#print axioms compactKahlerPowerDolbeaultClassNonzeroStatement
end CannasHarness.Smooth.Ch17KahlerPower


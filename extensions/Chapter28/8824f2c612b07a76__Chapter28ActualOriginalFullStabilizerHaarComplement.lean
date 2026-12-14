import CannasHarness.Chapter28ActualCompactFullHaarProjection
import CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualCompactFullHaarProjection
open CannasHarness.Chapter28ActualUnmarkedFullStabilizerDerivative
open CannasHarness.Chapter28ActualUnmarkedStabilizerSymplecticJet

variable {N E M : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N → Circle)
local notation "D" => CircleProductModel N
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iɢ" => 𝓘(ℝ,D)
local instance nativeAtlas : ChartedSpace D G := standardCircleProductChartedSpace N

/-- Literal native orbit tangent in the same ambient tangent frame. -/
def actualOriginalFullHaarOrbitRange (ψ : SmoothAction D G E M) (p : M) : Submodule ℝ E :=
  (mfderiv Iɢ Iₘ (fun g : G ↦ ψ.action g p) 1 : D →L[ℝ] E).toLinearMap.range

variable [T2Space M]
local instance nativeStabilizerMeasurable (ψ : SmoothAction D G E M) (p : M) :
    MeasurableSpace (ψ.stabilizer p) := borel (ψ.stabilizer p)
local instance nativeStabilizerBorel (ψ : SmoothAction D G E M) (p : M) :
    BorelSpace (ψ.stabilizer p) := ⟨rfl⟩
local instance nativeStabilizerCompact (ψ : SmoothAction D G E M) (p : M) :
    CompactSpace (ψ.stabilizer p) := actualUnmarkedStabilizer_compactSpace ψ p

/-- The true normalized Haar probability on the original full
stabilizer subtype, including every component. -/
def actualOriginalFullStabilizerHaar (ψ : SmoothAction D G E M) (p : M) :
    Measure (ψ.stabilizer p) :=
  actualCompactWholeHaar (H := (ψ.stabilizer p : Type))

theorem actualOriginalFullStabilizerHaar_univ (ψ : SmoothAction D G E M) (p : M) :
    actualOriginalFullStabilizerHaar ψ p univ = 1 :=
  measure_univ (μ := actualCompactWholeHaar (H := (ψ.stabilizer p : Type)))

theorem actualOriginalFullStabilizerHaar_preserved_left (ψ : SmoothAction D G E M) (p : M)
    (f : ψ.stabilizer p → E) (h : ψ.stabilizer p) :
    (∫ g : ψ.stabilizer p, f (h*g) ∂actualOriginalFullStabilizerHaar ψ p) =
      ∫ g : ψ.stabilizer p, f g ∂actualOriginalFullStabilizerHaar ψ p :=
  integral_mul_left_eq_self (μ := actualCompactWholeHaar (H := (ψ.stabilizer p : Type))) f h

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Average the projection against the true full subgroup, applying
the actual inverse native derivative in the integrand. -/
def actualOriginalFullHaarOrbitProjection (ψ : SmoothAction D G E M) (p : M)
    (P : E →L[ℝ] actualOriginalFullHaarOrbitRange ψ p) : E →ₗ[ℝ] actualOriginalFullHaarOrbitRange ψ p :=
  actualCompactFullHaarProjection (actualUnmarkedStabilizerNativeOperator ψ p)
    (actualUnmarkedStabilizerNativeOperator_continuous ψ p) (actualOriginalFullHaarOrbitRange ψ p) P

theorem actualOriginalFullHaarOrbitProjection_apply (ψ : SmoothAction D G E M) (p : M)
    (P : E →L[ℝ] actualOriginalFullHaarOrbitRange ψ p) (x : E) :
    actualOriginalFullHaarOrbitProjection ψ p P x =
      ∫ h : ψ.stabilizer p, P (mfderiv Iₘ Iₘ (ψ.action h.val⁻¹) p x)
        ∂actualOriginalFullStabilizerHaar ψ p := rfl

variable [FiniteDimensional ℝ E]

/-- The literal fixed orbit tangent has a full-H equivariant real
retraction. An initial ordinary projection is chosen in the proof;
the invariant complement is the kernel of its actual full Haar average. -/
theorem exists_actualOriginalFullHaarOrbitComplement (ψ : SmoothAction D G E M) (p : M) :
    let U := actualOriginalFullHaarOrbitRange ψ p
    ∃ P : E →L[ℝ] U, (∀ u : U, P u.val = u) ∧
      let A := actualOriginalFullHaarOrbitProjection ψ p P
      (∀ u : U, A u.val = u) ∧
        (∀ (h : ψ.stabilizer p) (x : E), A (actualUnmarkedFullStabilizerDerivative ψ p h x) = A x) ∧
        IsCompl U A.ker ∧
        ∀ (h : ψ.stabilizer p) (x : A.ker), actualUnmarkedFullStabilizerDerivative ψ p h x.val ∈ A.ker := by
  let U := actualOriginalFullHaarOrbitRange ψ p
  let R := actualUnmarkedStabilizerNativeOperator ψ p
  have hFix (h : ψ.stabilizer p) (u : U) : R h u.val = u.val :=
    actualUnmarkedStabilizerDerivative_fixes_orbit_range ψ p h u.val u.property
  exact exists_actualCompactFullHaarInvariantComplement R
    (actualUnmarkedStabilizerNativeOperator_continuous ψ p) U hFix

#print axioms actualOriginalFullStabilizerHaar_univ
#print axioms actualOriginalFullStabilizerHaar_preserved_left
#print axioms actualOriginalFullHaarOrbitProjection_apply
#print axioms exists_actualOriginalFullHaarOrbitComplement
end CannasHarness.Chapter28ActualOriginalFullStabilizerHaarComplement

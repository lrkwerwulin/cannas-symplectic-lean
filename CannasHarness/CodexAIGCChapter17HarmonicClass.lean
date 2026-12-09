import CannasHarness.CodexAIGCHodge

/-! Theorem 17.3 (PDF107:b011, continuation PDF108:b001):
the de Rham/harmonic isomorphism is through the actual class of the
representative, not just an arbitrary equivalence of vector spaces. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (RealCoordinates n) X]
  [MeasurableSpace X]
  {g : RiemannianMetric (RealCoordinates n) X}

/-- The actual class of a form satisfying the literal smoothness,
closedness, and L² harmonicity predicate, without requiring a theorem
that the span presentation of harmonics has no additional elements. -/
def complexClassOfHarmonic (m : HodgeIntegration g) (k : ℕ)
    (a : {α : ComplexForm (RealCoordinates n) X k // IsComplexHarmonic m α}) :
    ComplexDeRhamCohomology (E := RealCoordinates n) (M := X) k :=
  Quotient.mk _ (⟨a.1,Submodule.subset_span ⟨a.2.1,a.2.2.1⟩⟩ :
    complexDeRhamCocycles (E := RealCoordinates n) (M := X) k)

/-- Canonical unique actual representative form of the first isomorphism
in the continuation of Theorem 17.3, without an arbitrary equivalence
or any substitute of the span for literal harmonicity. -/
def canonicalComplexHarmonicRepresentativeStatement [CompactSpace X]
    [IsManifold 𝓘(ℝ, RealCoordinates n) ∞ X]
    (J : AlmostComplexStructure (RealCoordinates n) X) (w : SymplecticForm (RealCoordinates n) X)
    (metric : SmoothRiemannianMetric (RealCoordinates n) X)
    (m : HodgeIntegration metric.metric) (k : ℕ) : Prop :=
  IsKahler J w →
  (∀ (p : X) (u v : RealCoordinates n),
    (metric.metric p).bilinear u v = Form.eval₂ w.form p u (J.endomorphism p v)) →
  ∀ c : ComplexDeRhamCohomology (E := RealCoordinates n) (M := X) k,
    ∃! a : {α : ComplexForm (RealCoordinates n) X k // IsComplexHarmonic m α},
      complexClassOfHarmonic m k a = c

#print axioms complexClassOfHarmonic
#print axioms canonicalComplexHarmonicRepresentativeStatement
end CannasHarness.Smooth

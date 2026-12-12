import CannasHarness.Chapter27ActualOriginalLeafSignedAxis

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf.Raw
open Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold

section Native
variable {I J M : Type*} [Fintype I] [Fintype J] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The exact regular projected constraint and vanishing of the original
native derivative on its actual kernel, no supplied leaf chart or normal data. -/
theorem literal_constrained_original_height_signed_chart :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        let P := fun q => integerTransposeCovector A (μ q)
        let D : E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) :=
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p
        let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p
        Surjective D → (∀ u : E, D u=0 → B u=0) →
        HasNativeConstrainedSignedCriticalChart (E := E) P (fun q => μ q X) p :=
  actual_original_lower_leaf_signed_axis

/-- The exact original signed chart on the constraint when the original
height is already genuinely critical in the ambient manifold. -/
theorem literal_ambient_critical_implies_constrained_chart :
    letI := standardCircleProductChartedSpace I
    ∀ (A : I → J → ℤ)
      (ψ : SmoothAction (CircleProductModel I) (I → Circle) E M)
      (w : SymplecticForm E M) (μ : M → CircleProductModel I →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (X : CircleProductModel I) (p : M),
        let P := fun q => integerTransposeCovector A (μ q)
        let D : E →L[ℝ] (CircleProductModel J →L[ℝ] ℝ) :=
          mfderiv 𝓘(ℝ,E) 𝓘(ℝ,CircleProductModel J →L[ℝ] ℝ) P p
        Surjective D → mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q => μ q X) p=0 →
        HasNativeConstrainedSignedCriticalChart (E := E) P (fun q => μ q X) p := by
  letI := standardCircleProductChartedSpace I
  intro A ψ w μ hμ X p P D hD hCrit
  apply actual_original_lower_leaf_signed_axis A ψ w μ hμ X p hD
  intro u _
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) hCrit

end Native

section Linear
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- No hidden regular chart: nonvanishing on the true kernel gives
surjective actual product derivative directly. -/
theorem regular_constraint_and_scalar_pair
    (A : U →L[ℝ] Y) (B : U →L[ℝ] ℝ) (hA : Surjective A)
    (hB : ¬ ∀ u : U, A u=0 → B u=0) :
    Surjective (A.prod B) := by
  exact actual_constraint_scalar_pair_surjective A hA B (by push Not at hB; exact hB)
end Linear

#print axioms literal_constrained_original_height_signed_chart
#print axioms literal_ambient_critical_implies_constrained_chart
#print axioms regular_constraint_and_scalar_pair
end CannasHarness.Smooth.Ch27ActualRegularLeaf.Raw

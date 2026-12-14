import CannasHarness.HW23ActualCartanDifferential

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace HW23Raw
open CannasHarness.HW23

theorem cannas_HW23_1b_actual_Cartan_superderivation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun p : ℝ × M => Circle.exp p.1 • p.2)) :
    ∃ D : equivariant 𝓘(ℝ,E) M →ₗ[ℝ] equivariant 𝓘(ℝ,E) M,
      (∀ (k : ℕ) (a : formDegree 𝓘(ℝ,E) M (invariantForms 𝓘(ℝ,E) M) k) (p : Polynomial ℂ),
        D (a.val ⊗ₜ[ℝ] p) =
          invariantNativeExteriorDerivative M k (circleRotation_C2_of_nativeTime M h) a.val ⊗ₜ[ℝ] p -
          invariantInsert 𝓘(ℝ,E) M (circleOrbitField 𝓘(ℝ,E) M) (circleOrbitField_smooth 𝓘(ℝ,E) M h)
            (circleOrbitField_related 𝓘(ℝ,E) M h (circleRotation_MDifferentiable_of_nativeTime M h)) a.val
              ⊗ₜ[ℝ] (X*p))
      ∧ (∀ (k : ℕ) (a : equivariant 𝓘(ℝ,E) M), a ∈ totalDegree 𝓘(ℝ,E) M k →
          D a ∈ totalDegree 𝓘(ℝ,E) M (k+1))
      ∧ (∀ (k l : ℕ) (a b : equivariant 𝓘(ℝ,E) M), a ∈ totalDegree 𝓘(ℝ,E) M k →
          b ∈ totalDegree 𝓘(ℝ,E) M l →
          D (a*b) = D a * b + (-1:ℝ)^k • (a * D b)) := by
  refine ⟨actualCartanDifferential M h,?_,?_,?_⟩
  · intro k a p
    rw [actualCartanDifferential_tmul,actualCartanOrdinary,nativeOrdinaryD_eq_sameDegree M _ k a.val a.prop,
      actualCartanContraction]
  · intro k a ha
    exact actualCartanDifferential_degree M h ha
  · intro k l a b ha hb
    exact actualCartanDifferential_super M h ha hb

#print axioms cannas_HW23_1b_actual_Cartan_superderivation
end HW23Raw

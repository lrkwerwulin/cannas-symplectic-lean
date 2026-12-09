import CannasHarness.ActualScalarCriticalValues
import CannasHarness.IntegralLineWitness

set_option autoImplicit false
noncomputable section
open Set ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch27NativeIntegralCriticalWitness

open Ch27IntegerTorus Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27TorusDenseFree Ch27MomentComponentCriticalLocus

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- If any nonzero real moment direction is critical at a point, an integer
direction is critical there. The integer vector is nonzero in the Lie algebra,
not merely a nonidentity torsion point of the torus. -/
theorem actualMomentComponent_exists_integral_critical (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ),
      IsMomentMap ψ w μ → ∀ (p : M) (X : TorusVector n), X ≠ 0 →
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p : E →L[ℝ] ℝ) = 0 →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q (fun i ↦ (z i : ℝ))) p :
          E →L[ℝ] ℝ) = 0 := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm p X hX hcrit
  let m : Multiplicative (TorusVector n) →* PeriodOneGroup n :=
    (quotientCoordinatesAddHom n).toMultiplicative
  let G : AddSubgroup (TorusVector n) := ((ψ.stabilizer p).comap m).toAddSubgroup
  have hq : Continuous (fun x : TorusVector n ↦ m (Multiplicative.ofAdd x)) :=
    (quotientCoordinates_isOpenQuotientMap n).continuous
  have hG : IsClosed (G : Set (TorusVector n)) :=
    (periodOneTorus_stabilizer_isClosed n ψ p).preimage hq
  have hInt (z : Fin n → ℤ) : (fun i ↦ (z i : ℝ)) ∈ G := by
    have hh : quotientCoordinates (fun i ↦ (z i : ℝ)) = 0 :=
      (quotientCoordinates_eq_zero_iff _).2 ⟨z,rfl⟩
    change Multiplicative.ofAdd (quotientCoordinates (fun i ↦ (z i : ℝ))) ∈ ψ.stabilizer p
    rw [hh]
    exact (ψ.stabilizer p).one_mem
  have hline (t : ℝ) : t • X ∈ G :=
    (torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm X p).1 hcrit
      _ (subset_closure (mem_range_self t))
  obtain ⟨z,hz,hzG⟩ := IntegralLineWitness.exists_integral_line G hG hInt X hX hline
  let Z : TorusVector n := fun i ↦ (z i : ℝ)
  refine ⟨z,hz,(torus_momentComponent_critical_iff_fixed_oneParameter_closure n ψ w μ hm Z p).2 ?_⟩
  have hsub : range (periodOneTorusOneParameter Z) ⊆ (ψ.stabilizer p : Set (PeriodOneGroup n)) := by
    rintro _ ⟨t,rfl⟩
    exact hzG t
  exact fun g hg ↦ closure_minimal hsub (periodOneTorus_stabilizer_isClosed n ψ p) hg

end CannasHarness.Smooth.Ch27NativeIntegralCriticalWitness

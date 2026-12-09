import CannasHarness.NativeCompactTangentAverage
import CannasHarness.NativeSymplecticTangentRepresentation
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Manifold

namespace CannasHarness.NativeDelzant

variable {E H F M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    [MulAction (Multiplicative (UnitTorus n)) M] [ChartedSpace H (UnitTorus n)]
    {J : ModelWithCorners ℝ F H}
    [IsManifold (𝓘(ℝ, E)) 1 M] [IsManifold J 1 (UnitTorus n)]

local notation "MI" => 𝓘(ℝ, E)

/-- The actual fixed-point derivative of a jointly C¹ torus action admits
a symmetric positive-definite invariant bilinear form. This is built by
a genuine probability Haar average, not assumed on the tangent space. -/
theorem torusFixedPointRepresentation_invariant_inner
    (x : M) (hx : ∀ t : Multiplicative (UnitTorus n), t • x = x)
    (h : ContMDiff (J.prod MI) MI 1
      (fun p : UnitTorus n × M => Multiplicative.ofAdd p.1 • p.2)) :
    ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      (∀ u v, B u v = B v u) ∧
      (∀ u ≠ 0, 0 < B u u) ∧
      ∀ (t : Multiplicative (UnitTorus n)) u v,
        B (torusFixedPointRepresentation x hx h t u)
          (torusFixedPointRepresentation x hx h t v) = B u v := by
  let G := Multiplicative (UnitTorus n)
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := haarMeasure (⊤ : PositiveCompacts G)
  have hμ : μ Set.univ = 1 := by
    simpa only [PositiveCompacts.coe_top] using
      (haarMeasure_self (K₀ := (⊤ : PositiveCompacts G)))
  letI : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  have hμne : μ ≠ 0 := by
    intro he
    simp [he] at hμ
  let ρ : G →* (E →L[ℝ] E) := torusFixedPointRepresentation x hx h
  have hc : Continuous ρ :=
    (torusFixedPointRepresentation_continuous x hx h).comp (show Continuous (fun t : G => t.toAdd) from continuous_id)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let B := averagedInnerForm μ ρ e.toContinuousLinearMap hc
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u v
    exact averagedInner_symm μ ρ e.toContinuousLinearMap u v
  · intro u hu
    exact averagedInner_pos μ ρ e.toContinuousLinearMap hμne hc e.injective hu
  · intro t u v
    exact averagedInner_invariant μ ρ e.toContinuousLinearMap t u v

end CannasHarness.NativeDelzant

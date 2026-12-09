import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

/-- Pull back the original open-partial-homeomorphism atlas along one
actual homeomorphism. No topology on the source is changed. -/
@[implicit_reducible]
def pullChartedSpace {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := e.transOpenPartialHomeomorph '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := ⟨chartAt H (e x), chart_mem_atlas H (e x), rfl⟩

theorem pullChartedSpace_isManifold {H F X Y : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y]
    (I : ModelWithCorners ℝ F H) (n : ℕ∞ω) [IsManifold I n Y] (e : X ≃ₜ Y) :
    letI : ChartedSpace H X := pullChartedSpace e
    IsManifold I n X := by
  letI : ChartedSpace H X := pullChartedSpace e
  change IsManifold I n X
  refine { compatible := ?_ }
  intro a b ha hb
  change a ∈ e.transOpenPartialHomeomorph '' atlas H Y at ha
  change b ∈ e.transOpenPartialHomeomorph '' atlas H Y at hb
  rcases ha with ⟨a,ha,rfl⟩
  rcases hb with ⟨b,hb,rfl⟩
  have he : e.toOpenPartialHomeomorph.symm.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl Y := by
    rw [← Homeomorph.symm_toOpenPartialHomeomorph, ← Homeomorph.trans_toOpenPartialHomeomorph,
      Homeomorph.symm_trans_self, Homeomorph.refl_toOpenPartialHomeomorph]
  have eq : (e.transOpenPartialHomeomorph a).symm.trans (e.transOpenPartialHomeomorph b) =
      a.symm.trans b := by
    rw [Homeomorph.transOpenPartialHomeomorph_eq_trans, Homeomorph.transOpenPartialHomeomorph_eq_trans,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
      ← OpenPartialHomeomorph.trans_assoc e.toOpenPartialHomeomorph.symm, he,
      OpenPartialHomeomorph.refl_trans]
  rw [eq]
  exact (contDiffGroupoid n I).compatible ha hb

/-- Actual phase homeomorphism from the unit-period additive circle to
the existing analytic circle of unit complex numbers. -/
def unitAddCirclePhase : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

@[implicit_reducible]
def unitAddCircleChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (1 : ℝ)) :=
  pullChartedSpace unitAddCirclePhase

theorem unitAddCircle_analytic :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (1 : ℝ)) := unitAddCircleChartedSpace
    IsManifold (𝓡 1) ω (AddCircle (1 : ℝ)) :=
  pullChartedSpace_isManifold (𝓡 1) ω unitAddCirclePhase

end CannasHarness.NativeDelzant

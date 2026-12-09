import CannasHarness.NativeInvariantNeighborhood
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
namespace CannasHarness.NativeHaarChart
open NativeInvariantNeighborhood

variable {G M V : Type*} [Group G] [MulAction G M] [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : G →* (V ≃L[ℝ] V)) {U : Set M}
    (χ : invariantCore (G := G) U → V)

def orbitInCore (x : invariantCore (G := G) U) (g : G) :
    invariantCore (G := G) U :=
  ⟨g • x.val, (smul_mem_invariantCore_iff U g x.val).2 x.property⟩

def chartIntegrand (x : invariantCore (G := G) U) (g : G) : V :=
  ρ g (χ (orbitInCore x g⁻¹))

def averagedCoordinate (μ : Measure G) (x : invariantCore (G := G) U) : V :=
  ∫ g, chartIntegrand ρ χ x g ∂μ

omit [MeasurableSpace G] in
theorem chartIntegrand_translate (x : invariantCore (G := G) U) (h g : G) :
    chartIntegrand ρ χ (orbitInCore x h) (h*g) = ρ h (chartIntegrand ρ χ x g) := by
  have he : orbitInCore (orbitInCore x h) (h*g)⁻¹ = orbitInCore x g⁻¹ := by
    apply Subtype.ext
    simp [orbitInCore, mul_inv_rev, smul_smul]
  simp only [chartIntegrand, he, map_mul]
  rfl

theorem averagedCoordinate_equivariant [MeasurableMul G] (μ : Measure G) [IsMulLeftInvariant μ]
    (x : invariantCore (G := G) U) (h : G) :
    averagedCoordinate ρ χ μ (orbitInCore x h) = ρ h (averagedCoordinate ρ χ μ x) := by
  unfold averagedCoordinate
  rw [← integral_mul_left_eq_self (μ := μ) (chartIntegrand ρ χ (orbitInCore x h)) h]
  simp_rw [chartIntegrand_translate ρ χ x h]
  exact (ρ h).integral_comp_comm _

theorem averagedCoordinate_fixed_zero (μ : Measure G) (x : invariantCore (G := G) U)
    (hx : ∀ g : G, g • x.val = x.val) (hχ : χ x = 0) :
    averagedCoordinate ρ χ μ x = 0 := by
  have he (g : G) : orbitInCore x g = x := Subtype.ext (hx g)
  simp [averagedCoordinate, chartIntegrand, he, hχ]


section Centered
variable [TopologicalSpace M] [ChartedSpace V M] (p : M)

def centeredChart (x : invariantCore (G := G) (chartAt V p).source) : V :=
  chartAt V p x.val - chartAt V p p

theorem averagedCenteredChart_equivariant [MeasurableMul G] (μ : Measure G) [IsMulLeftInvariant μ]
    (x : invariantCore (G := G) (chartAt V p).source) (h : G) :
    averagedCoordinate ρ (centeredChart p) μ (orbitInCore x h) =
      ρ h (averagedCoordinate ρ (centeredChart p) μ x) :=
  averagedCoordinate_equivariant ρ (centeredChart p) μ x h

theorem averagedCenteredChart_at_fixed (μ : Measure G)
    (hp : ∀ g : G, g • p = p) :
    averagedCoordinate ρ (centeredChart p) μ
      ⟨p, fun g ↦ (hp g).symm ▸ mem_chart_source V p⟩ = 0 := by
  apply averagedCoordinate_fixed_zero ρ (centeredChart p) μ _ hp
  exact sub_self _

end Centered
end CannasHarness.NativeHaarChart

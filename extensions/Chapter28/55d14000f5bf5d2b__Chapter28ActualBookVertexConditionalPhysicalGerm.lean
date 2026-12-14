import CannasHarness.Chapter28ActualOriginalChartPhysicalSaturation
import CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Topology
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualBookVertexConditionalPhysicalGerm
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness
open CannasHarness.Chapter28ActualFiniteVertexHamiltonianJet
open CannasHarness.Chapter28ActualFiniteVertexStrictLieDirections
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookVertexExposingCircleFiber
open CannasHarness.Chapter28ActualBookVertexScalarFiberDiscrete
open CannasHarness.Chapter28ActualOriginalChartPhysicalSaturation

local notation "Dₙ" n => (Fin n → ℝ)
local notation "Vₙ" n => ActualBookUnitMoment n
local notation "Tₙ" n => ActualBookUnitTorus n

/-- The original scalar minimum preconnectedness is a hypothesis.
At this one vertex it makes the original fibre a singleton, which
allows the *specified* true centered chart to capture the entire
physical germ of the original range on a positive ball. -/
theorem actualBookVertex_scalarMinimum_preconnected_oneSheet_physicalGerm
    {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace (Dₙ n) (Tₙ n)] [LieGroup 𝓘(ℝ,Dₙ n) ∞ (Tₙ n)] [MulAction (Tₙ n) M]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
    (μ : M → Vₙ n) (hInv : ∀ (g : Tₙ n) (p : M), μ (g • p) = μ p)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Vₙ n) ∞ μ) (hConv : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient (Tₙ n) M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x)
    (hAct : ContMDiff (ModelWithCorners.prod 𝓘(ℝ,Dₙ n) 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : (Tₙ n)×M ↦ gp.1 • gp.2))
    (wForm : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hNondeg : ∀ (p : M) (v : E), (∀ u : E, wForm p v u = 0) → v = 0)
    (hHam : ∀ (p : M) (X : Dₙ n) (u : E),
      wForm p (actualOriginalVertexOrbitJet (D:=Dₙ n) (E:=E) (G:=Tₙ n) p X) u =
        (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q ↦ μ q X) p) u)
    (p : M) (hp : μ p ∈ originalRangeExtremePoints (range μ))
    (c : OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) (Quotient.mk'' p))
    (z : Fin n → ℤ)
    (hz : actualBookIntegralLieEmbedding n z ∈ actualStrictVertexLieDirections (range μ) (μ p))
    (hConn : IsPreconnected (actualBookScalarMomentAlong μ z ⁻¹' {actualBookScalarMomentAlong μ z p})) :
    let U := actualOriginalChartAmbientWindow μ hInv p c
    ∃ r : ℝ, 0 < r ∧ r ≤ c.radius ∧ IsCompact (μ '' Uᶜ) ∧
      Metric.ball (μ p) r ⊆ (μ '' Uᶜ)ᶜ ∧ μ ⁻¹' Metric.ball (μ p) r ⊆ U ∧
      range μ ∩ Metric.ball (μ p) r =
        {y : Vₙ n | y-μ p ∈ c.cone} ∩ Metric.ball (μ p) r := by
  obtain ⟨_,_,_,_,hOne⟩ :=
    actualBookExtremeScalarMinimum_discrete_and_preconnected_iff_original_singleton
      μ hInv hμ hConv w hAct wForm hNondeg hHam p hp z hz
  exact actualOriginalMomentChart_oneSheet_physicalGerm μ hInv hμ.continuous p c (hOne.mp hConn)

#print axioms actualBookVertex_scalarMinimum_preconnected_oneSheet_physicalGerm
end CannasHarness.Chapter28ActualBookVertexConditionalPhysicalGerm

import CannasHarness.Chapter30ActualTorusAmbientInverseChart
import CannasHarness.Chapter30ActualCouplingChartProductDensity
import CannasHarness.Chapter30ActualOriginalBookTorusCouplingEquivalence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Manifold MeasureTheory Metric TopologicalSpace Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawActualTorusChartPolynomial
open Ch30ActualCircleCoupling

/-- The raw rank-two normalization uses the product of genuine
four-dimensional chart and two-dimensional moment Lebesgue. -/
theorem raw_rank_two_product_jacobian
    (e : Fin 6≃Fin 4⊕Fin 2) :
    MeasurePreserving (bookActualTorusProductEuclideanCoordinates e)
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).prod (volume : Measure (Fin 2→ℝ)))
      (volume : Measure (EuclideanSpace ℝ (Fin 6))) :=
  book_actual_torus_product_euclidean_volume e

local notation "I2" => Fin 2
local notation "Y2" => Fin 2→ℝ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "H6" => E4×Y2
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E4 Z] [IsManifold 𝓘(ℝ,E4) ∞ Z]

/-- Exact chart-transported model density, integrated over an
actual precompact Borel chart cell. Produces an actual degree
≤1 polynomial and nonnegativity at every point of the ball. -/
theorem raw_rank_two_actual_coupling_chart_marginal
    {c : ℝ} (hc : 0<c) (β : Form E4 Z 2) (α : I2→Form E4 Z 1)
    (hα : ∀ i,(α i).IsSmooth)
    (hΩ : (actualNativeVectorCouplingForm (A:=actualNativeVectorDomainBall Y2 c) β α).IsSymplectic)
    (z : Z) (b : Basis (PairIndex 3) ℝ H6)
    (J : Finset (PairIndex 3)) (hJ : ∀ j∈J,(b j).1=0) (hJcard : J.card=2)
    (D C : Set E4) (hD : MeasurableSet D) (hDC : D⊆C) (hC : IsCompact C) (hCt : C⊆(chartAt E4 z).target) :
    let B := actualNativeVectorDomainBall Y2 c
    let t₀ : B := ⟨0,Metric.mem_ball_self hc⟩
    let W : Form H6 (Z×B) 2 := actualNativeVectorCouplingForm (A:=B) β α
    let a (p : H6) := ENNReal.ofReal (Real.sqrt (LinearMap.BilinForm.toMatrix b
      (bookNativeCouplingTensorBilin (E:=H6) (Form.inChart W (z,t₀) p))).det)
    ∃ Q : MvPolynomial I2 ℝ,Q.totalDegree≤1 ∧ (∀ t∈ball 0 c,0≤MvPolynomial.eval t Q) ∧
      Measure.map (Prod.snd : H6→Y2)
        ((((volume : Measure E4).restrict D).prod ((volume : Measure Y2).restrict (ball 0 c))).withDensity a)=
        ((volume : Measure Y2).restrict (ball 0 c)).withDensity (fun t => ENNReal.ofReal (MvPolynomial.eval t Q)) := by
  obtain ⟨Q,hQ,hPos,h⟩ := book_actual_coupling_chart_vector_polynomial_marginal
    β α hα hc z b J hJ hΩ (volume : Measure E4) (volume : Measure Y2) D C hD hDC hC hCt
  exact ⟨Q,by simpa only [hJcard] using hQ,hPos,h⟩

#print axioms raw_rank_two_product_jacobian
#print axioms raw_rank_two_actual_coupling_chart_marginal
end CannasHarness.Smooth.Ch30BookCircle.RawActualTorusChartPolynomial

import CannasHarness.Chapter30ActualMarkedPhaseHaarLocalChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold ENNReal CannasHarness.Smooth.Ch30ActualPhaseHaar
namespace CannasHarness.Smooth.Ch30ActualPhaseHaarRaw
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold

/-- Literal shift and total unit mass of the physical unit-period
circle, not a probability haircut on an arbitrary phase chart. -/
theorem raw_original_period_circle_haar (a : ℝ) :
    Measure.map (fun u : ℝ=>Circle.exp (2*Real.pi*u)) (volume.restrict (Ioc a (a+1))) =
      haarMeasure (⊤ : PositiveCompacts Circle) :=
  (actual_unit_period_circle_shifted_cell a).trans actual_unit_period_circle_eq_probability_haar

variable {I : Type} [Fintype I]
local notation "V" => (I→ℝ)
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "ID" => 𝓘(ℝ,D)
local instance : ChartedSpace D G := standardCircleProductChartedSpace I

theorem raw_original_marked_torus_period_box (a : V) :
    Measure.map (actualStockMarkedPhase (I:=I))
      (actualStockMarkedPhaseBasis.addHaar.restrict
        (actualStockMarkedPhaseJet '' (univ.pi fun i=>Ioc (a i) (a i+1)))) =
      haarMeasure (⊤ : PositiveCompacts G) :=
  actual_stock_phase_marked_basis_period_box_pushforward a

theorem raw_original_phase_native_chart_unit_Borel (x : D) :
    ∃ P : PartialDiffeomorph ID ID D G ∞,x∈P.source ∧
      (∀ z∈P.source,actualCoareaPhaseCoordinateDensity P (actualStockPhaseMulSmooth (I:=I)) z=1) ∧
      ∀ A : Set D,MeasurableSet A → A⊆P.source →
        (haarMeasure (⊤ : PositiveCompacts G)) (P '' A) =
          actualStockMarkedPhaseBasis.addHaar A := by
  obtain ⟨P,hP,_,_,hOne,hMass⟩ := exists_actual_stock_marked_phase_probability_haar_chart x
    univ isOpen_univ (mem_univ x)
  exact ⟨P,hP,hOne,fun A hA hP=> (hMass A hA hP).2⟩

#print axioms raw_original_period_circle_haar
#print axioms raw_original_marked_torus_period_box
#print axioms raw_original_phase_native_chart_unit_Borel
end CannasHarness.Smooth.Ch30ActualPhaseHaarRaw

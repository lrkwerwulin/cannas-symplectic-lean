import CannasHarness.Chapter11HoferNativeBishopInitialWordBootstrapBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1150000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology MeasureTheory
open scoped ContDiff Manifold Topology
namespace ActualHoferFarAffineWordBootstrap
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem original_real_jet_square_integrals_every_finite_order
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0))
    (m : ℕ) (hm : 4≤m) :
    ∃ r H : ℝ,0<r ∧ r<B.domainRadius ∧ 0≤H ∧
      ∀ᶠ n in atTop,∀ w : NativeBishopCRWord,0<w.length→w.length≤m→
        (∫ z in ball x r,‖nativeBishopCRWordJet (fun y=>W.chart (a n y,u n y)) w z‖^2 ∂ν)≤H := by
  obtain ⟨r,hr,hR,H,_,hH,_,hE⟩ := B.actual_word_budgets_all_finite_orders hη m hm
  exact ⟨r,H,hr,hR,hH,hE.mono (fun _ hn=>hn.1)⟩

#print axioms original_real_jet_square_integrals_every_finite_order
end ActualHoferFarAffineWordBootstrap

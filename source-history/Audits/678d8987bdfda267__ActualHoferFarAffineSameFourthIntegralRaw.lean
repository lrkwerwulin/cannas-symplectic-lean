import CannasHarness.Chapter11HoferNativeBishopSameAffineFourthEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19300000
set_option synthInstance.maxHeartbeats 1110000
noncomputable section
open Set Filter Function Metric Manifold Bundle MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace ActualHoferFarAffineFourth
open CannasHarness.Smooth
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E

theorem original_all_fourth_jet_square_integral
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
    let f := fun n z=>W.chart (a n z,u n z)
    let b := B.domainRadius/64
    let K := A 0
    let C := ‖K‖+nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F) K
    ∃ M₂ M₃ H₂ H₃ H₂₂ D : ℝ,0≤M₂ ∧ 0≤M₃ ∧ 0≤D ∧
      ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→(v=domainS ∨ v=domainT)→(w=domainS ∨ w=domainT)→
        let q := fun z=>fderiv ℝ (fun y=>fderiv ℝ (fun y'=>fderiv ℝ (f n) y' e) y v) z w
        (∫ z in ball x (B.domainRadius/256),
          ‖fderiv ℝ q z domainS‖^2+‖fderiv ℝ q z domainT‖^2 ∂ν)≤
          (8*nativeBishopCRMetricLower (Module.finBasis ℝ F)*
            nativeBishopCRMetricUpper (Module.finBasis ℝ F) K)*
            (14*(4*((B.coeffOneCap*G)^2*H₃)+3*H₂₂+6*((M₂*G^2)^2*H₂)+
              (M₃*G^4)^2*(∫ _ in ball x b,(1:ℝ) ∂ν))+((1+C)*D)^2*H₃) := by
  exact B.same_actual_local_fourth_energy hη

#print axioms original_all_fourth_jet_square_integral
end ActualHoferFarAffineFourth

import CannasHarness.Chapter11HoferNativeBishopActualThirdForceL2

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

theorem original_source_integral_budget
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
    ∃ M₂ M₃ H₂ H₃ H₂₂ : ℝ,0≤M₂ ∧ 0≤M₃ ∧
      ∀ᶠ n in atTop,∀ e v w : P,‖e‖≤1→(v=domainS ∨ v=domainT)→(w=domainS ∨ w=domainT)→
        let q := fun z=>fderiv ℝ (fun y=>fderiv ℝ (fun y'=>fderiv ℝ (f n) y' e) y v) z w
        let F₃ := nativeBishopCRThriceLinearizedForce A (f n) e v w
        (∫ z in ball x b,‖q z‖^2 ∂ν)≤H₃ ∧
        Integrable (fun z=>‖F₃ z‖^2) (Measure.restrict ν (ball x b)) ∧
        (∫ z in ball x b,‖F₃ z‖^2 ∂ν)≤
          14*(4*((B.coeffOneCap*G)^2*H₃)+3*H₂₂+6*((M₂*G^2)^2*H₂)+
            (M₃*G^4)^2*(∫ _ in ball x b,(1:ℝ) ∂ν)) := by
  exact B.same_actual_third_force_L2 hη

#print axioms original_source_integral_budget
end ActualHoferFarAffineFourth

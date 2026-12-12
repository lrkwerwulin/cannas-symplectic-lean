import CannasHarness.Chapter11HoferNativeSameCylindricalJAlignedReflection

/-! Actual nonlinear-chart pullback of the existing cylindrical
tensor. The operator uses the genuine forward and inverse chart
derivatives, not a supplied smooth coefficient replacing that tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000
noncomputable section
open Set Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem NativeHoferControlledOpenBallChart.pulledOperator_contDiffOn
    {f : X→Y} {A : X→L[ℝ]Y} {ρ b : ℝ}
    (q : NativeHoferControlledOpenBallChart f A ρ b) (B : Y→Y→L[ℝ]Y)
    (hB : ContDiffOn ℝ ∞ B q.chart.target) :
    ContDiffOn ℝ ∞ (q.pulledOperator B) q.chart.source := by
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ q.chart) q.chart.source :=
    (contDiffOn_infty_iff_fderiv_of_isOpen q.chart.open_source).mp q.smooth_forward |>.2
  have hI : ContDiffOn ℝ ∞ (fderiv ℝ q.chart.symm) q.chart.target :=
    (contDiffOn_infty_iff_fderiv_of_isOpen q.chart.open_target).mp q.smooth_inverse |>.2
  exact (hI.comp q.smooth_forward (fun _ hx=>q.chart.map_source hx)).clm_comp
    ((hB.comp q.smooth_forward (fun _ hx=>q.chart.map_source hx)).clm_comp hF)

open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "Z" => P×P
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_native_hofer_pulled_cylindrical_J_contDiffOn
    {f : Z→ℝ×E} {A : Z→L[ℝ](ℝ×E)} {ρ b : ℝ}
    (q : NativeHoferControlledOpenBallChart f A ρ b)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E) (anchor : M)
    (hAmb : ContDiffOn ℝ ∞ (nativeHoferAmbientCoordinateJ α R J anchor)
      (nativeHoferTargetExit (E:=E) anchor).source)
    (hS : (q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source=q.chart.source) :
    ContDiffOn ℝ ∞ (q.pulledOperator (nativeHoferAmbientCoordinateJ α R J anchor)) q.chart.source := by
  apply q.pulledOperator_contDiffOn
  apply hAmb.mono
  intro y hy
  have hx : q.chart.symm y∈(q.chart.trans (nativeHoferTargetExit (E:=E) anchor)).source :=
    hS.symm ▸ q.chart.map_target hy
  have hh : q.chart (q.chart.symm y)∈(nativeHoferTargetExit (E:=E) anchor).source := hx.2
  exact q.chart.right_inv hy ▸ hh

#print axioms NativeHoferControlledOpenBallChart.pulledOperator_contDiffOn
#print axioms actual_native_hofer_pulled_cylindrical_J_contDiffOn
end CannasHarness.Smooth.Ch11HoferNativeBoundary

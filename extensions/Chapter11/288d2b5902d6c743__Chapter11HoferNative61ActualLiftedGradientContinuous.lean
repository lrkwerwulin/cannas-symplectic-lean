import CannasHarness.Chapter11HoferNative61LiteralLiftedGradientMetric
import CannasHarness.Chapter11HoferNativeBubbleCRClosure

/-! Exact continuity of the original Euclidean two-column lifted
gradient from the true tangent jets, alpha, and the Reeb projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Complex Function Manifold Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem native_hofer_61_actual_lifted_length_first_jet_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (hJ : Continuous fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) (v : P) :
    ContinuousOn (fun z=>nativeHofer61LiftedLengthSq α R J (u z)
      (nativeHofer61ActualLiftedColumn u a z v)) W := by
  let V := fun z : P=>nativeBubbleDirection (E:=E) u z v
  have hV : ContinuousOn V W := native_bubble_actual_direction_continuousOn hW u hu v
  have hA : ContinuousOn (fun z : P=>fderiv ℝ a z v) W :=
    (ha.continuousOn_fderiv_of_isOpen hW (by simp)).clm_apply continuousOn_const
  have hCov : ContinuousOn (nativeHorizontalCovectorValue α ∘ V) W :=
    (native_horizontal_covector_value_continuous α hα).comp_continuousOn hV
  have hProj : ContinuousOn (nativeBubbleTotalReebProjection α R ∘ V) W :=
    (native_bubble_total_reeb_projection_continuous α hα R).comp_continuousOn hV
  have hQ : ContinuousOn
      (nativeHorizontalJQuadratic α J ∘ (nativeBubbleTotalReebProjection α R ∘ V)) W :=
    (native_horizontal_J_quadratic_continuous α hα J hJ).comp_continuousOn hProj
  exact ((hA.pow 2).add (hCov.pow 2)).add hQ

theorem native_hofer_61_actual_lifted_gradient_continuousOn
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (J : M→E→L[ℝ]E) (hJ : Continuous fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB))
    (u : P→M) (a : P→ℝ) {W : Set P} (hW : IsOpen W)
    (hu : ContMDiffOn IP IE ∞ u W) (ha : ContDiffOn ℝ ∞ a W) :
    ContinuousOn (nativeHofer61ActualLiftedGradient α R J u a) W := by
  have hS := native_hofer_61_actual_lifted_length_first_jet_continuousOn α hα R J hJ u a hW hu ha domainS
  have hT := native_hofer_61_actual_lifted_length_first_jet_continuousOn α hα R J hJ u a hW hu ha domainT
  exact Real.continuous_sqrt.comp_continuousOn (hS.add hT)

#print axioms native_hofer_61_actual_lifted_length_first_jet_continuousOn
#print axioms native_hofer_61_actual_lifted_gradient_continuousOn
end CannasHarness.Smooth.Ch11HoferNativeBubble

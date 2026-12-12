import CannasHarness.Chapter11HoferNativeActualChartVariableReflection
import CannasHarness.Chapter11HoferNativeSmallJReflectionJumpExample

/-! Literal signs and compatibility on the four-real-dimensional
target product; independently verify that both side limits give the
necessary and sufficient continuity criterion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 600000
noncomputable section
open Function Set Filter
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "Z" => P×P

theorem raw_actual_native_hofer_aligned_variable_reflection_four_dimensional
    (v : P→Z) (B : P→(Z→L[ℝ]Z)) {U : Set P} (hU : IsOpen U)
    (hSym : ∀ z∈U,(-z.1,z.2)∈U)
    (hEdge : ∀ z∈U,z.1=0→(v z).2=0)
    (hDiff : ContDiffOn ℝ 1 v (U∩{z : P|z.1≤0}))
    (hCont : ContinuousOn B (U∩{z : P|z.1≤0}))
    (hSq : ∀ z∈U∩{z : P|z.1≤0},∀ w : Z,B z (B z w)=-w)
    (hAligned : ∀ z∈U,z.1=0→∀ w : Z,((B z w).1,-(B z w).2)= -(B z (w.1,-w.2)))
    (hCR : ∀ z∈U∩{z : P|z.1<0},fderiv ℝ v z ((0:ℝ),1)=B z (fderiv ℝ v z ((1:ℝ),0))) :
    let f := fun z : P=>if z.1≤0 then v z else ((v (-z.1,z.2)).1,-(v (-z.1,z.2)).2)
    let C := nativeHoferVariableCoefficientExtension B
    ContDiffOn ℝ 1 f U ∧ EqOn f v (U∩{z : P|z.1≤0}) ∧
      ContinuousOn C U ∧
      (∀ z∈U,0≤z.1→∀ w : Z,
        C z w= -((B (-z.1,z.2) (w.1,-w.2)).1,-(B (-z.1,z.2) (w.1,-w.2)).2)) ∧
      (∀ z∈U,∀ w : Z,C z (C z w)=-w) ∧
      ∀ z∈U,fderiv ℝ f z ((0:ℝ),1)=C z (fderiv ℝ f z ((1:ℝ),0)) := by
  have hM : MapsTo nativeHoferSourceMirror U U := hSym
  have hA : ∀ z∈U,z.1=0→nativeHoferBoundaryAnticommutes (B z) := hAligned
  obtain ⟨hf,hLeft,_hParity,hC,_hCL,hCQ,hC2,hEquation⟩ :=
    actual_native_hofer_aligned_variable_real_boundary_reflection v B hU hM hEdge hDiff hCont hSq hA hCR
  exact ⟨hf,hLeft,hC,fun _ hz h w=>congrArg (fun L : Z→L[ℝ]Z=>L w) (hCQ ⟨hz,h⟩),hC2,hEquation⟩

theorem raw_actual_native_hofer_variable_edge_limits_and_continuity
    (B : P→(Z→L[ℝ]Z)) {U : Set P} (hU : IsOpen U) (hSym : ∀ z∈U,(-z.1,z.2)∈U)
    (hB : ContinuousOn B (U∩{z : P|z.1≤0})) {z : P} (hz : z∈U) (hz0 : z.1=0) :
    let C := nativeHoferVariableCoefficientExtension B
    let Q : Z→L[ℝ]Z := -((nativeHoferTargetConjugation : Z→L[ℝ]Z).comp ((B z).comp nativeHoferTargetConjugation))
    Tendsto C (𝓝[U∩{z : P|z.1<0}] z) (𝓝 (B z)) ∧
      Tendsto C (𝓝[U∩{z : P|0<z.1}] z) (𝓝 Q) ∧
      (ContinuousAt C z ↔ ∀ w : Z,((B z w).1,-(B z w).2)= -(B z (w.1,-w.2))) ∧
      ‖Q-B z‖≤2*‖B z-nativeHoferBoundaryStandardJ‖ := by
  exact ⟨(actual_native_hofer_variable_coefficient_one_sided_limits B hSym hB hz hz0).1,
    (actual_native_hofer_variable_coefficient_one_sided_limits B hSym hB hz hz0).2,
    actual_native_hofer_variable_coefficient_continuousAt_iff B hU hSym hB hz hz0,
    native_hofer_reflection_jump_norm_bound (B z)⟩

#print axioms raw_actual_native_hofer_aligned_variable_reflection_four_dimensional
#print axioms raw_actual_native_hofer_variable_edge_limits_and_continuity

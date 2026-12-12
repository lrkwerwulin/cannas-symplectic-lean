import CannasHarness.Chapter11HoferNativeSmoothPulledBoundaryCoefficient
import CannasHarness.Chapter11HoferNativeReflectionLipschitzPaste

/-! The reflected source coefficient itself: on the given actual
reflected curve f the branches are C(f) and -K C(K f) K. These are
genuine C¹ representatives with chain-rule bounds. Their coincident
values on the axis do not assert coincident derivative there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Filter Metric Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => V×V
local notation "O" => W→L[ℝ]W

def nativeHoferReflectedCoefficientLinear : O→L[ℝ]O :=
  let K : O := nativeHoferTargetConjugation
  show O→L[ℝ]O from -((ContinuousLinearMap.compL ℝ W W W K).comp ((ContinuousLinearMap.compL ℝ W W W).flip K))

theorem native_hofer_reflected_coefficient_linear_value (A : O) :
    nativeHoferReflectedCoefficientLinear A=nativeHoferReflectedCoefficient A := rfl

def nativeHoferReflectionLeftBranch (C : W→O) (f : P→W) : P→O := fun z=>C (f z)
def nativeHoferReflectionRightBranch (C : W→O) (f : P→W) : P→O :=
  fun z=>nativeHoferReflectedCoefficient (C (nativeHoferTargetConjugation (f z)))

theorem native_hofer_true_branch_derivative_estimates
    (C : W→O) (f : P→W) (z : P)
    (hf : DifferentiableAt ℝ f z) (hL : DifferentiableAt ℝ C (f z))
    (hR : DifferentiableAt ℝ C (nativeHoferTargetConjugation (f z))) :
    let K : O := nativeHoferTargetConjugation
    let DL := fderiv ℝ C (f z)
    let DR := fderiv ℝ C (K (f z))
    let D := fderiv ℝ f z
    fderiv ℝ (nativeHoferReflectionLeftBranch C f) z=DL.comp D ∧
    fderiv ℝ (nativeHoferReflectionRightBranch C f) z=
      nativeHoferReflectedCoefficientLinear.comp (DR.comp (K.comp D)) ∧
    ‖fderiv ℝ (nativeHoferReflectionLeftBranch C f) z‖≤‖DL‖*‖D‖ ∧
    ‖fderiv ℝ (nativeHoferReflectionRightBranch C f) z‖≤‖DR‖*‖D‖ := by
  let K : O := nativeHoferTargetConjugation
  let DL := fderiv ℝ C (f z)
  let DR := fderiv ℝ C (K (f z))
  let D := fderiv ℝ f z
  let T : O→L[ℝ]O := nativeHoferReflectedCoefficientLinear
  have hLF : HasFDerivAt (nativeHoferReflectionLeftBranch C f) (DL.comp D) z :=
    hL.hasFDerivAt.comp z hf.hasFDerivAt
  have hKF : HasFDerivAt (fun w=>K (f w)) (K.comp D) z := K.hasFDerivAt.comp z hf.hasFDerivAt
  have hC : HasFDerivAt (fun w=>C (K (f w))) (DR.comp (K.comp D)) z := hR.hasFDerivAt.comp z hKF
  have hF : HasFDerivAt (nativeHoferReflectionRightBranch C f) (T.comp (DR.comp (K.comp D))) z := by
    have he : (fun w=>T (C (K (f w))))=nativeHoferReflectionRightBranch C f := by
      funext w
      exact native_hofer_reflected_coefficient_linear_value _
    have hv : HasFDerivAt (fun w=>T (C (K (f w)))) (T.comp (DR.comp (K.comp D))) z :=
      T.hasFDerivAt.comp z hC
    exact he ▸ hv
  refine ⟨hLF.fderiv,hF.fderiv,?_,?_⟩
  · rw [hLF.fderiv]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  · rw [hF.fderiv]
    change ‖T.comp (DR.comp (K.comp D))‖≤‖DR‖*‖D‖
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg DR) (norm_nonneg D)) (fun w=>?_)
    change ‖T (DR (K (D w)))‖≤(‖DR‖*‖D‖)*‖w‖
    rw [show T (DR (K (D w)))=nativeHoferReflectedCoefficient (DR (K (D w))) from
      native_hofer_reflected_coefficient_linear_value _]
    calc
      _≤‖DR (K (D w))‖ := native_hofer_reflected_coefficient_norm_le _
      _≤‖DR‖*‖K (D w)‖ := DR.le_opNorm _
      _=‖DR‖*‖D w‖ := by rw [show ‖K (D w)‖=‖D w‖ from native_hofer_target_conjugation_norm_apply _]
      _≤‖DR‖*(‖D‖*‖w‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg DR)
      _=(‖DR‖*‖D‖)*‖w‖ := (mul_assoc _ _ _).symm

/-- The actual reflected coefficient has two explicitly identified
C¹ extensions from the two sides, the chain rule bound for each,
and a common local Lipschitz bound valid through their seam. -/
structure NativeHoferReflectedCoefficientLipschitz (C : W→O) (v : P→W) (U : Set P) : Prop where
  leftC1 : ContDiffOn ℝ 1 (nativeHoferReflectionLeftBranch C (nativeHoferEvenOddExtension v)) U
  rightC1 : ContDiffOn ℝ 1 (nativeHoferReflectionRightBranch C (nativeHoferEvenOddExtension v)) U
  eqLeft : EqOn (nativeHoferVariableCoefficientExtension (fun z=>C (v z)))
    (nativeHoferReflectionLeftBranch C (nativeHoferEvenOddExtension v)) (U∩nativeHoferCRClosedLeft)
  eqRight : EqOn (nativeHoferVariableCoefficientExtension (fun z=>C (v z)))
    (nativeHoferReflectionRightBranch C (nativeHoferEvenOddExtension v)) (U∩nativeHoferCRClosedRight)
  branchJetBounds : ∀ z∈U,
    let f := nativeHoferEvenOddExtension v
    let L := nativeHoferReflectionLeftBranch C f
    let R := nativeHoferReflectionRightBranch C f
    ‖fderiv ℝ L z‖≤‖fderiv ℝ C (f z)‖*‖fderiv ℝ f z‖ ∧
    ‖fderiv ℝ R z‖≤‖fderiv ℝ C (nativeHoferTargetConjugation (f z))‖*‖fderiv ℝ f z‖
  continuous : ContinuousOn (nativeHoferVariableCoefficientExtension (fun z=>C (v z))) U
  commonLocalBound : ∀ p∈U,∃ ρ>0,∃ b : NNReal,
    let H := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let f := nativeHoferEvenOddExtension v
    let L := nativeHoferReflectionLeftBranch C f
    let R := nativeHoferReflectionRightBranch C f
    ball p ρ⊆U ∧ LipschitzOnWith b H (ball p ρ) ∧
    ∀ z∈ball p ρ, ‖fderiv ℝ L z‖≤(b:ℝ) ∧ ‖fderiv ℝ R z‖≤(b:ℝ) ∧
      (z.1<0→HasFDerivAt H (fderiv ℝ L z) z) ∧
      (0<z.1→HasFDerivAt H (fderiv ℝ R z) z)

theorem actual_native_hofer_reflected_coefficient_lipschitz
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r)) :
    NativeHoferReflectedCoefficientLipschitz C v U := by
  let f := nativeHoferEvenOddExtension v
  let K : O := nativeHoferTargetConjugation
  let T : O→L[ℝ]O := nativeHoferReflectedCoefficientLinear
  let B : P→O := fun z=>C (v z)
  let H := nativeHoferVariableCoefficientExtension B
  let L := nativeHoferReflectionLeftBranch C f
  let R := nativeHoferReflectionRightBranch C f
  have hKIm : MapsTo (fun z=>K (f z)) U (ball (0:W) r) := by
    intro z hz
    rw [mem_ball_zero_iff]
    change ‖nativeHoferTargetConjugation (f z)‖<r
    rw [native_hofer_target_conjugation_norm_apply]
    exact mem_ball_zero_iff.mp (hIm hz)
  have hC₁ : ContDiffOn ℝ 1 C (ball (0:W) r) := hC.of_le (by simp)
  have hLeftC1 : ContDiffOn ℝ 1 L U := hC₁.comp hf hIm
  have hRightInner : ContDiffOn ℝ 1 (fun z=>C (K (f z))) U :=
    hC₁.comp (K.contDiff.comp_contDiffOn hf) hKIm
  have hRightC1 : ContDiffOn ℝ 1 R U := by
    have he : (fun w=>T (C (K (f w))))=R := by
      funext w
      exact native_hofer_reflected_coefficient_linear_value _
    have hC' : ContDiffOn ℝ 1 (fun w=>T (C (K (f w)))) U := T.contDiff.comp_contDiffOn hRightInner
    exact he ▸ hC' 
  have hEdge (z : P) (hz : z∈U) (h₀ : z.1=0) : nativeHoferBoundaryAnticommutes (B z) := by
    have he : f z=v z := native_hofer_even_odd_left v h₀.le
    have hI : v z∈ball (0:W) r := he ▸ hIm hz
    change nativeHoferBoundaryAnticommutes (C (v z))
    rw [hStd (v z) hI (hTrace z hz h₀)]
    exact native_hofer_target_conjugation_anticommutes
  have hL : EqOn H L (U∩nativeHoferCRClosedLeft) := by
    intro z hz
    change nativeHoferVariableCoefficientExtension B z=C (f z)
    rw [native_hofer_variable_coefficient_left B hz.2,show f z=v z from native_hofer_even_odd_left v hz.2]
  have hR : EqOn H R (U∩nativeHoferCRClosedRight) := by
    intro z hz
    change nativeHoferVariableCoefficientExtension B z=nativeHoferReflectedCoefficient (C (K (f z)))
    rw [native_hofer_variable_coefficient_closed_right B hEdge hz,
      show f z=K (v (nativeHoferSourceMirror z)) from native_hofer_even_odd_right v hTrace hz.1 hz.2,
      show K (K (v (nativeHoferSourceMirror z)))=v (nativeHoferSourceMirror z) from
        native_hofer_target_conjugation_involutive _]
  have hBundle := native_hofer_matching_C1_branches_local_lipschitz H L R hU hLeftC1 hRightC1 hL hR
  refine ⟨hLeftC1,hRightC1,hL,hR,?_,hBundle.1,hBundle.2⟩
  intro z hz
  have hD : DifferentiableAt ℝ f z := ((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have hDL : DifferentiableAt ℝ C (f z) :=
    ((hC₁ _ (hIm hz)).contDiffAt (isOpen_ball.mem_nhds (hIm hz))).differentiableAt one_ne_zero
  have hDR : DifferentiableAt ℝ C (K (f z)) :=
    ((hC₁ _ (hKIm hz)).contDiffAt (isOpen_ball.mem_nhds (hKIm hz))).differentiableAt one_ne_zero
  exact (native_hofer_true_branch_derivative_estimates C f z hD hDL hDR).2.2

#print axioms native_hofer_reflected_coefficient_linear_value
#print axioms native_hofer_true_branch_derivative_estimates
#print axioms actual_native_hofer_reflected_coefficient_lipschitz
end CannasHarness.Smooth.Ch11HoferNativeBoundary

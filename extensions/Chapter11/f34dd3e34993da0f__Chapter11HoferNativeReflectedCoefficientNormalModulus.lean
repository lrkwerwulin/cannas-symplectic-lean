import CannasHarness.Chapter11HoferNativeAlignedReflectionLocallyLipschitz

/-! Immediate quantitative consequence along the actual normal
direction: near an axis point the reflected tensor's difference
from the standard tensor is bounded by the same Lipschitz constant
times the source normal distance. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10600000
noncomputable section
open Set Metric
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => V×V

theorem actual_native_hofer_reflected_coefficient_linear_axis_modulus
    (C : W→W→L[ℝ]W) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r)) :
    let H := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    ∀ p∈U,p.1=0→∃ δ>0,∃ k : NNReal,ball p δ⊆U ∧ LipschitzOnWith k H (ball p δ) ∧
      ∀ z∈ball p δ,‖H z-nativeHoferBoundaryStandardJ‖≤(k:ℝ)*|z.1| := by
  let H := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
  change ∀ p∈U,p.1=0→∃ δ>0,∃ k : NNReal,ball p δ⊆U ∧ LipschitzOnWith k H (ball p δ) ∧
    ∀ z∈ball p δ,‖H z-nativeHoferBoundaryStandardJ‖≤(k:ℝ)*|z.1|
  intro p hp hp₀
  have h := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨δ,hδ,k,hBall,hLip,_hD⟩ := h.commonLocalBound p hp
  refine ⟨δ,hδ,k,hBall,hLip,fun z hz=>?_⟩
  let w : P := (0,z.2)
  have hw : w∈ball p δ := by
    have hdz : ‖z-p‖<δ := by simpa only [mem_ball,dist_eq_norm] using hz
    apply mem_ball.mpr
    rw [dist_eq_norm]
    apply lt_of_le_of_lt ?_ hdz
    change ‖((0:ℝ)-p.1,z.2-p.2)‖≤‖(z.1-p.1,z.2-p.2)‖
    simpa only [hp₀,sub_zero,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg (z.2-p.2))] using
      (le_max_right ‖z.1‖ ‖z.2-p.2‖)
  have hell : nativeHoferEvenOddExtension v w=v w := native_hofer_even_odd_left v (by
    change (0:ℝ)≤0
    exact le_rfl)
  have hStdW : H w=nativeHoferBoundaryStandardJ := by
    have he := h.eqLeft (show w∈U∩nativeHoferCRClosedLeft from ⟨hBall hw,by
      change (0:ℝ)≤0
      exact le_rfl⟩)
    change H w=C (nativeHoferEvenOddExtension v w) at he
    rw [he,hell]
    exact hStd (v w) (hell ▸ hIm (hBall hw)) (hTrace w (hBall hw) rfl)
  have hDist : dist z w=|z.1| := by
    rw [dist_eq_norm]
    change ‖(z.1-(0:ℝ),z.2-z.2)‖=|z.1|
    rw [sub_zero,sub_self,Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg _),Real.norm_eq_abs]
  have hb := hLip.dist_le_mul z hz w hw
  change dist (H z) (H w)≤(k:ℝ)*dist z w at hb
  rw [hDist,dist_eq_norm,hStdW] at hb
  exact hb

#print axioms actual_native_hofer_reflected_coefficient_linear_axis_modulus
end CannasHarness.Smooth.Ch11HoferNativeBoundary

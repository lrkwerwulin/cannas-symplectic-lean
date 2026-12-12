import CannasHarness.Chapter11HoferNativeCRUniformMultiplierStrongL2

/-! Classical product rule for the actual varying continuous
bilinear operator. Its local C¹ proof supplies genuine ball tests
for the same smooth approximants, only inside the given open domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15700000
set_option synthInstance.maxHeartbeats 875000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRBilinearSourceValue (B : P→D) (q u : P→W) (z : P) : W := B z (q z) (u z)

def nativeHoferCRBilinearSourceDerivative (B dB : P→D) (q u Hq Hu : P→W) (z : P) : W :=
  dB z (q z) (u z)+B z (Hq z) (u z)+B z (q z) (Hu z)

theorem native_hofer_CR_true_bilinear_source_derivative
    (B : P→D) (q u : P→W) (z e : P)
    (hB : DifferentiableAt ℝ B z) (hq : DifferentiableAt ℝ q z) (hu : DifferentiableAt ℝ u z) :
    fderiv ℝ (nativeHoferCRBilinearSourceValue B q u) z e=
      nativeHoferCRBilinearSourceDerivative B (fun x=>fderiv ℝ B x e)
        q u (fun x=>fderiv ℝ q x e) (fun x=>fderiv ℝ u x e) z := by
  unfold nativeHoferCRBilinearSourceValue nativeHoferCRBilinearSourceDerivative
  rw [fderiv_clm_apply (hB.clm_apply hq) hu,fderiv_clm_apply hB hq]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

theorem native_hofer_CR_locally_C1_ball_first_weak_test
    (p : P) (γ : ℝ) (hγ : 0<γ) (u : P→W) {U : Set P} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) (hBU : closedBall p γ⊆U)
    (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p γ)
    (e : P) (he : e=domainS∨e=domainT) :
    NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p γ)) u
      (fun z=>fderiv ℝ u z e) φ e := by
  let a := p.1-γ
  let b := p.1+γ
  let c := p.2-γ
  let d := p.2+γ
  have hab : a≤b := by dsimp [a,b]; linarith
  have hcd : c≤d := by dsimp [c,d]; linarith
  have hRect : Ioo a b×ˢIoo c d=ball p γ := by
    change Ioo (p.1-γ) (p.1+γ)×ˢIoo (p.2-γ) (p.2+γ)=ball p γ
    rw [←Real.ball_eq_Ioo,←Real.ball_eq_Ioo,ball_prod_same]
  have hClosed : nativeHoferCRClosedRectangle a b c d=closedBall p γ := by
    change Icc (p.1-γ) (p.1+γ)×ˢIcc (p.2-γ) (p.2+γ)=closedBall p γ
    rw [←Real.closedBall_eq_Icc,←Real.closedBall_eq_Icc,closedBall_prod_same]
  have hφR : tsupport φ⊆Ioo a b×ˢIoo c d := hRect.symm ▸ hS
  have hSR : ball p γ⊆nativeHoferCRTestRectangle a b c d := by
    rw [←hRect]
    exact prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  have hR : NativeHoferCRWeakVectorTestIdentity (nativeHoferCRRectMeasure a b c d) u
      (fun z=>fderiv ℝ u z e) φ e :=
    native_hofer_CR_vector_first_weak_test_rectangle u hU hu a b c d hab hcd
      (hClosed.symm ▸ hBU) φ hφ hφR e he
  exact native_hofer_CR_weak_test_nested_restriction ν hSR u (fun z=>fderiv ℝ u z e) φ e hS hR

#print axioms native_hofer_CR_true_bilinear_source_derivative
#print axioms native_hofer_CR_locally_C1_ball_first_weak_test
end CannasHarness.Smooth.Ch11HoferNativeBoundary

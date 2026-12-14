import CannasHarness.Chapter16ActualHW12AmbientFSForm
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! In the genuine one-complex-dimensional affine chart, compute the
given normalized logarithmic form on all real tangent pairs. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000

noncomputable section
open scoped ContDiff
namespace CannasHarness.Ch16HW12Log
open Ch16ActualPotential Ch17ActualKahlerProduct

local notation "V" => HW12ChartCoord 0
local notation "Cov" => V →L[ℝ] ℝ
local notation "AltTwo" => V [⋀^Fin 2]→L[ℝ] ℝ
local notation "ρ" => hw12OriginalAffinePotential (n:=0)

/-- The actual differentials of the real and imaginary coordinate of
the affine line. The coordinate functions themselves are real-linear. -/
def hw12CP1dx : Cov := Complex.reCLM.comp ((hw12Coordinate (0 : Fin 1)).restrictScalars ℝ)
def hw12CP1dy : Cov := Complex.imCLM.comp ((hw12Coordinate (0 : Fin 1)).restrictScalars ℝ)

theorem hw12CP1_coordinate_differentials (z : V) :
    fderiv ℝ (fun p : V => (p 0).re) z = hw12CP1dx ∧
    fderiv ℝ (fun p : V => (p 0).im) z = hw12CP1dy :=
  ⟨hw12CP1dx.hasFDerivAt.fderiv,hw12CP1dy.hasFDerivAt.fderiv⟩

local notation "X" => hw12CP1dx
local notation "Y" => hw12CP1dy

def hw12CP1den (p : V) : ℝ := X p ^ 2 + Y p ^ 2 + 1

theorem hw12CP1den_pos (z : V) : 0 < hw12CP1den z :=
  add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _)) zero_lt_one

theorem hw12CP1rho_eval (z : V) : ρ z = Real.log (hw12CP1den z) := by
  unfold hw12OriginalAffinePotential hw12OriginalAffineSquareSum hw12CP1den
  rw [Fin.sum_univ_one,Complex.normSq_apply]
  change Real.log ((z 0).re * (z 0).re + (z 0).im * (z 0).im + 1) =
    Real.log ((z 0).re ^ 2 + (z 0).im ^ 2 + 1)
  simp only [pow_two]

def hw12CP1denD (z : V) : Cov := (2 * X z) • X + (2 * Y z) • Y

theorem hw12CP1den_hasFDerivAt (z : V) :
    HasFDerivAt hw12CP1den (hw12CP1denD z) z := by
  have h1 : HasFDerivAt X X z := hw12CP1dx.hasFDerivAt
  have h2 : HasFDerivAt Y Y z := hw12CP1dy.hasFDerivAt
  have h := ((h1.mul h1).add (h2.mul h2)).add_const (1 : ℝ)
  have he : hw12CP1den = (fun w : V => X w * X w + Y w * Y w + 1) := by
    funext w
    simp only [hw12CP1den,pow_two]
  have hd : hw12CP1denD z = (X z • X + X z • X) + (Y z • Y + Y z • Y) := by
    apply ContinuousLinearMap.ext
    intro w
    change (2 * X z) * X w + (2 * Y z) * Y w =
      (X z * X w + X z * X w) + (Y z * Y w + Y z * Y w)
    ring
  rw [he,hd]
  exact h

private theorem rho_hasFDerivAt (z : V) :
    HasFDerivAt ρ ((hw12CP1den z)⁻¹ • hw12CP1denD z) z := by
  rw [show ρ = (fun w => Real.log (hw12CP1den w)) from funext hw12CP1rho_eval]
  exact (hw12CP1den_hasFDerivAt z).log (hw12CP1den_pos z).ne'

private def rotationNumerator (v : V) : Cov := (2 * Y v) • X - (2 * X v) • Y

private theorem numerator_value (z v : V) :
    rotationNumerator v z = 2 * (X z * Y v - Y z * X v) := by
  simp only [rotationNumerator,sub_apply,
    smul_apply,smul_eq_mul]
  ring

private theorem J_x (v : V) : X (modelJ V v) = -Y v := by
  rw [modelJ_apply]
  change (Complex.I * v 0).re = -(v 0).im
  simp [Complex.mul_re]

private theorem J_y (v : V) : Y (modelJ V v) = X v := by
  rw [modelJ_apply]
  change (Complex.I * v 0).im = (v 0).re
  simp [Complex.mul_im]

private theorem DC_value (z v : V) :
    potentialTrueDC ρ z v = rotationNumerator v z * (hw12CP1den z)⁻¹ := by
  rw [potentialTrueDC_value,(rho_hasFDerivAt z).fderiv,numerator_value]
  simp only [hw12CP1denD,add_apply,smul_apply,
    smul_eq_mul,J_x,J_y]
  ring

private theorem DC_dot (z u v : V) :
    fderiv ℝ (potentialTrueDC ρ) z u v =
      rotationNumerator v z * (-(hw12CP1den z ^ 2)⁻¹) * hw12CP1denD z u +
        (hw12CP1den z)⁻¹ * rotationNumerator v u := by
  let e : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hs : ContDiff ℝ ∞ (potentialTrueDC ρ) :=
    contDiffOn_univ.mp (potentialTrueDC_smooth isOpen_univ
      hw12OriginalAffinePotential_smooth.contDiffOn)
  have hd : DifferentiableAt ℝ (potentialTrueDC ρ) z := hs.contDiffAt.differentiableAt (by simp)
  have h1 := e.hasFDerivAt.comp z hd.hasFDerivAt
  change HasFDerivAt (fun w => potentialTrueDC ρ w v)
    (e.comp (fderiv ℝ (potentialTrueDC ρ) z)) z at h1
  rw [show (fun w => potentialTrueDC ρ w v) =
    (fun w => rotationNumerator v w * (hw12CP1den w)⁻¹) from funext (fun w => DC_value w v)] at h1
  have hi := (hasDerivAt_inv (hw12CP1den_pos z).ne').comp_hasFDerivAt z (hw12CP1den_hasFDerivAt z)
  have hn : HasFDerivAt (rotationNumerator v) (rotationNumerator v) z :=
    (rotationNumerator v).hasFDerivAt
  have h2 := hn.mul hi
  have h := congrArg (fun B : Cov => B u) (h1.fderiv.symm.trans h2.fderiv)
  simpa only [e,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
    add_apply,smul_apply,smul_eq_mul,mul_assoc,Function.comp_apply] using h

/-- The genuine native alternating dx ∧ dy, with dx first. -/
def hw12CP1dxWedgeDy : AltTwo :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (hw12CP1dx.smulRight (hw12CovectorToAltOne Y))

theorem hw12CP1dxWedgeDy_eval (u v : V) :
    hw12CP1dxWedgeDy ![u,v] = X u * Y v - Y u * X v := by
  have h0 : Fin.removeNth (0 : Fin 2) ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  rw [hw12CP1dxWedgeDy,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  norm_num [h0,h1,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply,hw12CovectorToAltOne]
  change X u * Y v + -(X v * Y u) = X u * Y v - Y u * X v
  ring

/-- Original coefficient and sign, with no restriction to a frame pair. -/
theorem hw12CP1FS_eval (z u v : V) :
    hw12ActualAmbientFS z ![u,v] = (X u * Y v - Y u * X v) / (hw12CP1den z)^2 := by
  change hw12ActualPotentialAltTwo ρ z ![u,v] = _
  rw [hw12ActualPotentialAltTwo_readout isOpen_univ
    hw12OriginalAffinePotential_smooth.contDiffOn (Set.mem_univ z) u v,
    potentialTrueRealTwoForm_value, DC_dot, DC_dot]
  simp only [numerator_value,hw12CP1denD,add_apply,
    smul_apply,smul_eq_mul]
  set d := hw12CP1den z with he
  have hNZ : d ≠ 0 := (hw12CP1den_pos z).ne'
  rw [← inv_pow]
  field_simp [hNZ]
  rw [he]
  unfold hw12CP1den
  ring

theorem hw12CP1FS_affineCoordinateFormula (z : V) :
    hw12ActualAmbientFS z = (1 / (hw12CP1den z)^2) • hw12CP1dxWedgeDy := by
  apply ContinuousAlternatingMap.ext
  intro w
  have he : (![w 0,w 1] : Fin 2 → V) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← he,hw12CP1FS_eval,ContinuousAlternatingMap.smul_apply,hw12CP1dxWedgeDy_eval]
  simp [div_eq_mul_inv,mul_comm]

#print axioms hw12CP1_coordinate_differentials
#print axioms hw12CP1rho_eval
#print axioms hw12CP1den_hasFDerivAt
#print axioms hw12CP1dxWedgeDy_eval
#print axioms hw12CP1FS_eval
#print axioms hw12CP1FS_affineCoordinateFormula
end CannasHarness.Ch16HW12Log

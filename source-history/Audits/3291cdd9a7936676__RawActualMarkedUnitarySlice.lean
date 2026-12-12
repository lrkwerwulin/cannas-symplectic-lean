import CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.MarkedUnitarySliceRAW
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Chapter28ActualMarkedHaarSliceForm
open CannasHarness.Chapter28ActualMarkedHaarInvariantPolar
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
open CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
open CannasHarness.Chapter28NativeHermitianModelCopy

def rot : Circle→*(ℂ≃L[ℝ]ℂ) := ContinuousLinearEquiv.smulLeft
theorem hc : Continuous (fun g : Circle↦(rot g).toContinuousLinearMap) :=
  (ContinuousLinearMap.mul ℝ ℂ).continuous.comp continuous_subtype_val

def area : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun x y : ℂ↦x.re*y.im-x.im*y.re)
    (fun x y z↦by simp only [Complex.add_re,Complex.add_im];ring)
    (fun r x y↦by simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul];ring)
    (fun x y z↦by simp only [Complex.add_re,Complex.add_im];ring)
    (fun r x y↦by simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul];ring)

theorem area_apply (x y : ℂ) : area x y=x.re*y.im-x.im*y.re := rfl
theorem ha : area.IsAlt := fun x↦by rw [area_apply]; ring
theorem hn : area.Nondegenerate := by
  constructor
  · intro x h
    apply Complex.ext
    · simpa [area_apply] using h Complex.I
    · simpa [area_apply] using h 1
  · intro x h
    apply Complex.ext
    · simpa [area_apply] using h Complex.I
    · simpa [area_apply] using h 1
theorem hB (g : Circle) (u v : ℂ) : area (rot g u) (rot g v)=area u v := by
  change area ((g:ℂ)*u) ((g:ℂ)*v)=area u v
  calc
    _=Complex.normSq (g:ℂ)*area u v := by
      simp only [area_apply,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    _=_ := by rw [Circle.normSq_coe,one_mul]

local notation "U" => NativeHermitianModel (actualMarkedHaarHermitianData rot hc area ha hn)
local notation "C" => actualMarkedHermitianOriginalCoordinates rot hc area ha hn
local notation "Q" => actualMarkedNativeUnitaryRep rot hc area ha hn hB
local notation "J" => actualMarkedHaarSliceJ rot hc area
local notation "R" => actualHaarNormalCoord rot hc

/-- The compatible operator is nonvacuously tested on the
actual transported first unit vector of the original plane. -/
theorem raw_fixed_polar_square_one : J (J (R (1:ℂ)))=-(R (1:ℂ)) :=
  actualMarkedHaarSliceJ_square rot hc area ha hn _

theorem raw_polar_compatible_positive :
    0<actualMarkedHaarSliceForm rot hc area (R (1:ℂ)) (J (R (1:ℂ))) := by
  apply (actualMarkedHaarSliceJ_compatible rot hc area ha hn).2
  intro h
  have h0 : (1:ℂ)=0 := (R).injective (h.trans (map_zero (R)).symm)
  norm_num at h0

/-- Actual old-facing coordinates of the actual unitary action:
the original half-turn acts by -1 on the nonzero vector. -/
theorem raw_unitary_half_turn : C (Q (-(1:Circle)) ((C).symm (1:ℂ)))=(-1:ℂ) := by
  rw [actualMarkedNativeUnitaryRep_original,ContinuousLinearEquiv.apply_symm_apply]
  change (((-(1:Circle)):Circle):ℂ)*(1:ℂ)=-1
  simp

/-- Imaginary part matches the original positive area, not a
sign-reversed symplectic convention. -/
theorem raw_original_hermitian_imag :
    (inner ℂ ((C).symm (1:ℂ)) ((C).symm Complex.I)).im=1 := by
  rw [actualMarkedHermitian_imag_original,ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply,area_apply]
  simp

theorem raw_unitary_original_real_dimension : finrank ℂ U=1 :=
  actualMarkedUnitarySlice_complex_dimension rot hc area ha hn 1 (by norm_num [Complex.finrank_real_complex])

end CannasHarness.MarkedUnitarySliceRAW

#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceOperator
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceOperator_skew
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceOperator_injective
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceOperator_commutes
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceJ
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceJ_square
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceJ_compatible
#print axioms CannasHarness.Chapter28ActualMarkedHaarInvariantPolar.actualMarkedHaarSliceJ_commutes
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedHaarHermitianData
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedNativeUnitaryRep
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedHermitianOriginalCoordinates
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedNativeUnitaryRep_original
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedHermitian_imag_original
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedNativeUnitaryRep_faithful_iff
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedUnitarySlice_complex_dimension
#print axioms CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice.actualMarkedNativeUnitaryRep_orbit_contMDiff
#print axioms CannasHarness.MarkedUnitarySliceRAW.raw_fixed_polar_square_one
#print axioms CannasHarness.MarkedUnitarySliceRAW.raw_polar_compatible_positive
#print axioms CannasHarness.MarkedUnitarySliceRAW.raw_unitary_half_turn
#print axioms CannasHarness.MarkedUnitarySliceRAW.raw_original_hermitian_imag
#print axioms CannasHarness.MarkedUnitarySliceRAW.raw_unitary_original_real_dimension

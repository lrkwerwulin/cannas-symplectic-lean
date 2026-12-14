import CannasHarness.Chapter16ActualInterleavedComplexRealification
import CannasHarness.Chapter16ActualKahlerTopOrientation
import CannasHarness.Chapter14ActualComplexAtlasDerivativeOverlap
import Mathlib.LinearAlgebra.Determinant

/-! The matrix in the literal real chart basis is the true
realification of the complex differential. The sign is thus positive
for the actual chart change, even without a chosen Kähler tensor. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

noncomputable section
open Set Function Module
open scoped Manifold ContDiff

namespace CannasHarness.Ch16KahlerOverlap
open Ch16KahlerTop Ch17ActualKahlerChart Chapter14ActualComplexification
variable {n : ℕ}
local notation "V" => KahlerCoord n
local notation "Slots" => PairIndex n

theorem kahlerInterleavedBasis_repr (v : V) (s : Slots) :
    (kahlerChartComplexOrientationBasis n).repr v s =
      kahlerChartInterleavedCoordinates n v s := by
  simp only [kahlerChartComplexOrientationBasis,Basis.map_repr,LinearEquiv.symm_symm,
    LinearEquiv.trans_apply,Pi.basisFun_repr]

def kahlerComplexCoefficientMatrix (D : V →ₗ[ℂ] V) : Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) D

theorem kahlerComplexCoefficientMatrix_entry (D : V →ₗ[ℂ] V) (i j : Fin n) :
    kahlerComplexCoefficientMatrix D i j = D (kahlerCoordinate j) i := by
  simp only [kahlerComplexCoefficientMatrix,LinearMap.toMatrix_apply,
    Pi.basisFun_apply,Pi.basisFun_repr,kahlerCoordinate]

theorem kahlerRealChartMatrix_actual_realification (D : V →ₗ[ℂ] V) :
    LinearMap.toMatrix (kahlerChartComplexOrientationBasis n) (kahlerChartComplexOrientationBasis n)
      (D.restrictScalars ℝ) = interleavedComplexRealification (kahlerComplexCoefficientMatrix D) := by
  ext s t
  obtain ⟨i,b⟩ := s
  obtain ⟨j,c⟩ := t
  rw [LinearMap.toMatrix_apply,kahlerChartComplexOrientationBasis_is_frame,
    kahlerInterleavedBasis_repr,LinearMap.restrictScalars_apply]
  cases b <;> cases c
  · exact (congrArg Complex.re (kahlerComplexCoefficientMatrix_entry D i j)).symm
  · change (D (Complex.I • kahlerCoordinate j) i).re =
      -(kahlerComplexCoefficientMatrix D i j).im
    rw [map_smul,kahlerComplexCoefficientMatrix_entry]
    exact Complex.I_mul_re _
  · exact (congrArg Complex.im (kahlerComplexCoefficientMatrix_entry D i j)).symm
  · change (D (Complex.I • kahlerCoordinate j) i).im =
      (kahlerComplexCoefficientMatrix D i j).re
    rw [map_smul,kahlerComplexCoefficientMatrix_entry]
    exact Complex.I_mul_im _

theorem kahlerActualRealDet_restrict (D : V →ₗ[ℂ] V) :
    LinearMap.det (D.restrictScalars ℝ) = Complex.normSq (LinearMap.det D) := by
  rw [← LinearMap.det_toMatrix (kahlerChartComplexOrientationBasis n),
    kahlerRealChartMatrix_actual_realification,interleavedComplexRealification_det,
    kahlerComplexCoefficientMatrix,LinearMap.det_toMatrix]

section ActualAtlas
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
variable [IsManifold 𝓘(ℂ,KahlerCoord n) 1 M]
local notation "IR" => 𝓘(ℝ,V)

theorem kahlerActualOverlap_real_restricts_complex (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x) =
      (fderiv ℂ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).restrictScalars ℝ :=
  (cx_real_chart_overlap_fderiv V M a b x ha hb).trans
    (cx_chart_overlap_restrict_complex_at_actual_point V M a b x ha hb)

theorem kahlerActualOverlap_real_injective (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    Injective (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)) := by
  rw [cx_real_chart_overlap_fderiv V M a b x ha hb]
  exact (cxNativeRealChartDerivEquiv V M b x hb).injective.comp
    (cxNativeRealChartDerivEquiv V M a x ha).symm.injective

theorem kahlerActualOverlap_det_formula (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).toLinearMap.det =
      Complex.normSq (fderiv ℂ (cxActualAtlasOverlap V M a b : V → V)
        (chartAt V a x)).toLinearMap.det := by
  rw [kahlerActualOverlap_real_restricts_complex a b x ha hb]
  exact kahlerActualRealDet_restrict _

theorem kahlerActualOverlap_det_pos (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source) :
    0 < (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).toLinearMap.det := by
  rw [kahlerActualOverlap_det_formula a b x ha hb]
  apply Complex.normSq_pos.mpr
  let f := fderiv ℂ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)
  have hi : Injective f.toLinearMap := by
    have h := kahlerActualOverlap_real_injective a b x ha hb
    rw [kahlerActualOverlap_real_restricts_complex a b x ha hb] at h
    exact h
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)

theorem kahlerActualOverlap_forward_change (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source)
    (v : TangentSpace IR x) :
    cxRealChartD V M b x v =
      fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)
        (cxRealChartD V M a x v) := by
  rw [cx_real_chart_overlap_fderiv V M a b x ha hb]
  change cxRealChartD V M b x v =
    cxRealChartD V M b x (cxRealChartDInv V M a x (cxRealChartD V M a x v))
  rw [show cxRealChartDInv V M a x (cxRealChartD V M a x v) = v from
    DFunLike.congr_fun (cx_real_chart_deriv_left V M a x ha) v]

theorem kahlerActualOverlap_positive_frame_iff (a b x : M)
    (ha : x ∈ (chartAt V a).source) (hb : x ∈ (chartAt V b).source)
    (v : Slots → TangentSpace IR x) :
    0 < (kahlerChartComplexOrientationBasis n).det (cxRealChartD V M a x ∘ v) ↔
    0 < (kahlerChartComplexOrientationBasis n).det (cxRealChartD V M b x ∘ v) := by
  let L := (fderiv ℝ (cxActualAtlasOverlap V M a b : V → V) (chartAt V a x)).toLinearMap
  have hv : (cxRealChartD V M b x ∘ v) = L ∘ (cxRealChartD V M a x ∘ v) := by
    funext i
    exact kahlerActualOverlap_forward_change a b x ha hb (v i)
  rw [hv,Basis.det_comp,mul_pos_iff_of_pos_left (kahlerActualOverlap_det_pos a b x ha hb)]
end ActualAtlas

#print axioms kahlerInterleavedBasis_repr
#print axioms kahlerComplexCoefficientMatrix_entry
#print axioms kahlerRealChartMatrix_actual_realification
#print axioms kahlerActualRealDet_restrict
#print axioms kahlerActualOverlap_real_restricts_complex
#print axioms kahlerActualOverlap_real_injective
#print axioms kahlerActualOverlap_det_formula
#print axioms kahlerActualOverlap_det_pos
#print axioms kahlerActualOverlap_forward_change
#print axioms kahlerActualOverlap_positive_frame_iff

end CannasHarness.Ch16KahlerOverlap

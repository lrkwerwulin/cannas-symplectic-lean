import CannasHarness.Chapter28ActualOriginalMoserNativeSection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function ContinuousAlternatingMap
open scoped Manifold ContDiff
namespace RawActualOriginalMoserFieldOnWindow
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07TwoFormNondegenerateOpen
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualNativeComparisonPencilWindow
open CannasHarness.Chapter28ActualNativeMoserInverseField
open CannasHarness.Chapter28ActualNativeMoserFieldChart
open CannasHarness.Chapter28ActualNativeMoserFieldSymmetry
open CannasHarness.Chapter28ActualOriginalMoserFieldOnWindow
open CannasHarness.Chapter28ActualOriginalMoserNativeSection

abbrev P := ℝ×ℝ
local notation "A₁" => (P [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (P [⋀^Fin 2]→L[ℝ]ℝ)

def dy : A₁ := ofSubsingletonLIE (0:Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
def area : A₂ := alternatizeUncurryFin ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dy)
def pencil : ℝ→Form P P 2 := fun _ _↦area
def primitive : Form P P 1 := fun _↦dy

theorem area_apply (u v:P) : area ![u,v]=u.1*v.2-v.1*u.2 := by
  rw [area,actualRadialAlternatize_one_eval]
  rfl

theorem area_radicalZero : radicalZero area := by
  rintro ⟨u,v⟩ h
  have hu : u=0 := by simpa only [area_apply,Prod.fst,Prod.snd,mul_one,zero_mul,sub_zero] using h (0,1)
  have hv : v=0 := by
    have hg := h (1,0)
    rw [area_apply] at hg
    simp only [mul_zero,one_mul,zero_sub,neg_eq_zero] at hg
    exact hg
  exact Prod.ext hu hv

theorem raw_original_signed_field (t:ℝ) (q:P) :
    actualNativeMoserInverseField pencil primitive t q=(-1,0) := by
  apply (radicalZero_iff_curry_injective area).mp area_radicalZero
  calc
    area.curryLeft (actualNativeMoserInverseField pencil primitive t q)=-dy :=
      actualNativeMoserInverseField_contraction pencil primitive t q area_radicalZero
    _=area.curryLeft ((-1,0):P) := by
      symm
      apply ContinuousAlternatingMap.ext
      intro w
      have hw : w=![w 0] := by funext i; fin_cases i; rfl
      rw [hw]
      change area ![((-1,0):P),w 0]=-(w 0).2
      rw [area_apply]
      ring

theorem raw_original_signed_field_true_native_chart (t:ℝ) (q:P) :
    actualNativeMoserFieldChartValue pencil primitive q (t,q)=(-1,0) := by
  unfold actualNativeMoserFieldChartValue
  simp [OpenPartialHomeomorph.refl_symm,raw_original_signed_field]

#print axioms actualMoserCurryInvertible
#print axioms actualMoserContractionInverse_contDiffOn
#print axioms actualNativeMoserInverseField_zero
#print axioms actualNativeMoserInverseField_contraction_eval
#print axioms actualNativeMoserFieldChartValue_eq
#print axioms actualNativeMoserFieldChartValue_contDiffOn
#print axioms actualOriginalComparisonMoserChart_contDiffOn
#print axioms actualNativeMoserInverseField_equivariant
#print axioms actualOriginalMoserInverseField_moment_tangent
#print axioms actualNativeComparisonPencil_hasDerivAt_time
#print axioms exists_actualOriginalMoserInverseFieldOnWindow
#print axioms actualOriginalComparisonMoserNativeSection_smoothOn
#print axioms raw_original_signed_field
#print axioms raw_original_signed_field_true_native_chart

end RawActualOriginalMoserFieldOnWindow

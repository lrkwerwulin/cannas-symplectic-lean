import CannasHarness.Chapter28ActualBookTransverseBasicDifference

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualBookTransverseBasicDifference
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMixedComparisonSectionJets
open CannasHarness.Chapter28ActualMixedComparisonTensorDescends
open CannasHarness.Chapter28ActualTransverseComparisonForm
open CannasHarness.Chapter28ActualBookTransverseBasicDifference

abbrev Mixed := ℝ×(ℝ×ℝ)
def genuineMixArea : LinearMap.BilinForm ℝ Mixed :=
  LinearMap.mk₂ ℝ (fun u v↦u.2.1*v.2.2-u.2.2*v.2.1)
    (by intros; simp [add_mul]; ring)
    (by intros; simp [smul_eq_mul]; ring)
    (by intros; simp [mul_add]; ring)
    (by intros; simp [smul_eq_mul]; ring)

theorem raw_mixed_horizontal_true_nonzero_fiber :
    genuineMixArea (100,1,0) (-900,0,1)=1 := by
  have hAlt : genuineMixArea.IsAlt := by
    intro u
    change u.2.1*u.2.2-u.2.2*u.2.1=0
    ring
  have hHor (a:ℝ) (v:Mixed) : genuineMixArea (a,0) v=0 := by
    change (0:ℝ)*v.2.2-0*v.2.1=0
    simp
  have h := horizontalBilin_eq_transverse genuineMixArea hAlt hHor (100,1,0) (-900,0,1)
  rw [h]
  change (1:ℝ)*1-0*0=1
  norm_num

abbrev P := ℝ×ℝ
local notation "Iₚ" => 𝓘(ℝ,P)
local instance prodAtlas : ChartedSpace P P := prodChartedSpace ℝ ℝ ℝ ℝ

def actualMixedIdentity : PartialDiffeomorph Iₚ Iₚ P P ∞ :=
  (Diffeomorph.refl Iₚ P ∞).toPartialDiffeomorph

theorem raw_actual_nonzero_native_transverse_velocity :
    (mfderiv 𝓘(ℝ,ℝ) Iₚ (fun y:ℝ↦actualMixedIdentity (5,y)) (-3:ℝ):ℝ→L[ℝ]P) (2:ℝ)=(0,2) := by
  have h := actualNativeMixedChart_fiber_jet (D:=ℝ) actualMixedIdentity (5:ℝ) (-3:ℝ)
    (mem_univ _) (2:ℝ)
  change _=(mfderiv Iₚ Iₚ (id:P→P) (5,-3):P→L[ℝ]P) (0,2) at h
  rw [mfderiv_id] at h
  exact h

#print axioms actualNativeAngularRightTranslation
#print axioms actualNativeMixedChart_angular_jet_range
#print axioms actualNativeMixedChart_fiber_jet
#print axioms horizontalBilin_eq_transverse
#print axioms actualNativeMixedTensor_eq_at_fixedAngle
#print axioms actualNativeMixedFixedAngle_eq_identity
#print axioms actualTransverseComparisonForm_eq_pullback_at
#print axioms actualTransverseComparisonForm_smooth_closed
#print axioms exists_actualBookTransverseBasicDifference
#print axioms raw_mixed_horizontal_true_nonzero_fiber
#print axioms raw_actual_nonzero_native_transverse_velocity
end RawActualBookTransverseBasicDifference

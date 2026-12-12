import CannasHarness.Chapter28ActualFullStabilizerProductTorus

/-! Actual phases INCLUDING zero coordinates. Later use the proved
full-H character surjection, not an assumed diagonal action witness. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Complex Metric
namespace CannasHarness.Chapter28ComplexEqualNormPhase

theorem exists_circle_mul_of_norm_eq (z w : ℂ) (h : ‖z‖=‖w‖) :
    ∃u : Circle,(u : ℂ)*z=w := by
  by_cases hz : z=0
  · have hw : w=0 := norm_eq_zero.mp (by simpa only [hz,norm_zero] using h.symm)
    exact ⟨1,by simp [hz,hw]⟩
  · have hn : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
    let u : Circle := ⟨w/z,mem_sphere_zero_iff_norm.mpr (by rw [norm_div,← h,div_self hn])⟩
    exact ⟨u,div_mul_cancel₀ w hz⟩

end CannasHarness.Chapter28ComplexEqualNormPhase

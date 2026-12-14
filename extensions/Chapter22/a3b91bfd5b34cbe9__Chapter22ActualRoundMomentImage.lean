import CannasHarness.Chapter26ActualHW20RoundRestriction
import Mathlib.Analysis.Real.Sqrt

/-! Cannas §22.3, pp.135–136, b009 and b014. The upper half-line is
an exact image, not merely an upper bound from nonnegative squared norm.
Work on the exact normalized model already used in the HW20 reduction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
namespace CannasHarness.Smooth.Ch22RoundImage
open Ch26HW20Hopf
local notation "V" n => RoundC n

/-- Keep the undetermined additive constant of the original example. -/
def roundMoment (n : ℕ) (c : ℝ) (z : V n) : ℝ :=
  -(1/2) * bookSquareNorm z + c

theorem roundMoment_normalized (n : ℕ) :
    roundMoment n (1/2) = bookRoundMoment n := rfl

theorem roundMoment_at_zero (n : ℕ) (c : ℝ) :
    roundMoment n c 0 = c := by simp [roundMoment,bookSquareNorm]

theorem roundMoment_le (n : ℕ) (c : ℝ) (z : V n) :
    roundMoment n c z ≤ c := by
  unfold roundMoment bookSquareNorm
  nlinarith [sq_nonneg ‖z‖]

theorem roundMoment_eq_top_iff (n : ℕ) (c : ℝ) (z : V n) :
    roundMoment n c z = c ↔ z = 0 := by
  constructor
  · intro h
    have hh : ‖z‖ ^ 2 = 0 := by
      unfold roundMoment bookSquareNorm at h
      linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
  · rintro rfl
    exact roundMoment_at_zero n c

def coordinateRay (n : ℕ) (r : ℝ) : V n :=
  r • EuclideanSpace.basisFun (Fin (n+1)) ℂ 0

theorem coordinateRay_norm (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ‖coordinateRay n r‖ = r := by
  rw [coordinateRay,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
    (EuclideanSpace.basisFun (Fin (n+1)) ℂ).orthonormal.norm_eq_one 0,mul_one]

theorem roundMoment_ray (n : ℕ) (c η : ℝ) (hη : η ≤ c) :
    roundMoment n c (coordinateRay n (Real.sqrt (2*(c-η)))) = η := by
  rw [roundMoment,bookSquareNorm,coordinateRay_norm _ _ (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith)]
  ring

theorem roundMoment_range (n : ℕ) (c : ℝ) :
    Set.range (roundMoment n c) = Set.Iic c := by
  ext η
  constructor
  · rintro ⟨z,rfl⟩
    exact roundMoment_le n c z
  · intro h
    exact ⟨coordinateRay n (Real.sqrt (2*(c-η))),roundMoment_ray n c η h⟩

theorem roundMoment_fiber_iff (n : ℕ) (c η : ℝ) (hη : η ≤ c) (z : V n) :
    roundMoment n c z = η ↔ ‖z‖ = Real.sqrt (2*(c-η)) := by
  rw [roundMoment,bookSquareNorm]
  constructor
  · intro h
    have hh : ‖z‖ ^ 2 = 2*(c-η) := by linarith
    rw [← hh,Real.sqrt_sq (norm_nonneg _)]
  · intro h
    rw [h,Real.sq_sqrt (by linarith)]
    ring

theorem roundMoment_fiber_below (n : ℕ) (c η : ℝ) (hη : η < c) :
    (roundMoment n c) ⁻¹' {η} = sphere (0 : V n) (Real.sqrt (2*(c-η))) := by
  ext z
  simpa only [mem_preimage,mem_singleton_iff,mem_sphere,dist_zero_right] using
    roundMoment_fiber_iff n c η hη.le z

theorem roundMoment_fiber_endpoint (n : ℕ) (c : ℝ) :
    (roundMoment n c) ⁻¹' {c} = {0} := by
  ext z
  exact roundMoment_eq_top_iff n c z

theorem roundMoment_fiber_above (n : ℕ) (c η : ℝ) (hη : c < η) :
    (roundMoment n c) ⁻¹' {η} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  have h : roundMoment n c z = η := hz
  exact hη.not_ge (h ▸ roundMoment_le n c z)

#print axioms roundMoment_normalized
#print axioms roundMoment_at_zero
#print axioms roundMoment_eq_top_iff
#print axioms roundMoment_range
#print axioms roundMoment_fiber_below
#print axioms roundMoment_fiber_endpoint
#print axioms roundMoment_fiber_above
end CannasHarness.Smooth.Ch22RoundImage

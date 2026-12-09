import CannasHarness.NativeMomentActualFiberTangent

noncomputable section
open scoped BigOperators

namespace CannasHarness.NativeDelzant

private theorem dot_zero_of_momentKernel {n : ℕ} {z v : Fin n → ℂ}
    (hv : fderiv ℝ standardMoment z v = 0) (i : Fin n) :
    (z i).re * (v i).re + (z i).im * (v i).im = 0 := by
  have h := congrFun hv i
  rw [fderiv_standardMoment_at_coordinate] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)

private theorem coordinateOmega_eq_zero_of_perp {z v u : ℂ}
    (hz : z ≠ 0) (hv : z.re * v.re + z.im * v.im = 0)
    (hu : z.re * u.re + z.im * u.im = 0) : coordinateOmega v u = 0 := by
  by_cases h : z.re = 0
  · have hi : z.im ≠ 0 := by
      intro hz'
      exact hz (Complex.ext h hz')
    simp only [h, zero_mul, zero_add] at hv hu
    simp [coordinateOmega, (mul_eq_zero.mp hv).resolve_left hi,
      (mul_eq_zero.mp hu).resolve_left hi]
  · apply (mul_eq_zero.mp (show z.re * coordinateOmega v u = 0 by
        unfold coordinateOmega
        linear_combination u.im * hv - v.im * hu)).resolve_left h

/-- At all points, regular or singular, the ambient symplectic
annihilator of the actual fiber velocities is precisely the kernel of
the moment differential. -/
theorem standardMoment_actualFiber_annihilator {n : ℕ} (z v : Fin n → ℂ) :
    (∀ u, actualMomentFiberVelocity z u → standardOmega v u = 0) ↔
      fderiv ℝ standardMoment z v = 0 := by
  constructor
  · intro hv
    funext i
    rw [fderiv_standardMoment_at_coordinate]
    let a : Fin n → ℝ := fun j => if j = i then 1 else 0
    have h := hv _ (standardRotationVelocity_in_actual_fiber z a)
    unfold standardOmega at h
    have he : (∑ j, coordinateOmega (v j) (standardRotationVelocity a z j)) =
        coordinateOmega (v i) (standardRotationVelocity a z i) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        simp [standardRotationVelocity, a, hj, coordinateOmega]
      · simp
    rw [he] at h
    simp only [standardRotationVelocity, a, if_pos rfl, mul_one, coordinateOmega,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, mul_one, zero_add,
      mul_neg, sub_neg_eq_add] at h
    change 2 * Real.pi * ((z i).re * (v i).re + (z i).im * (v i).im) = 0
    linear_combination h
  · intro hv u hu
    unfold standardOmega
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : z i = 0
    · simp [actualMomentFiberVelocity_zero_coordinate hu i hi, coordinateOmega]
    · exact coordinateOmega_eq_zero_of_perp hi (dot_zero_of_momentKernel hv i)
        (dot_zero_of_momentKernel (actualMomentFiberVelocity_kernel hu) i)

/-- Inside the symplectic coordinate subspace corresponding to the
nonzero coordinates, the actual fiber tangent equals its annihilator. -/
theorem standardMoment_actualFiber_visible_annihilator {n : ℕ} (z v : Fin n → ℂ)
    (hv : ∀ i, z i = 0 → v i = 0) :
    (∀ u, actualMomentFiberVelocity z u → standardOmega v u = 0) ↔
      actualMomentFiberVelocity z v :=
  (standardMoment_actualFiber_annihilator z v).trans
    ⟨fun h => (actualMomentFiberVelocity_iff z v).2 ⟨h,hv⟩, actualMomentFiberVelocity_kernel⟩

/-- The ambient annihilator splits uniquely into an actual fiber
velocity and a vector supported on the vanishing coordinates. -/
theorem standardMoment_annihilator_unique_split {n : ℕ} (z v : Fin n → ℂ)
    (hv : ∀ u, actualMomentFiberVelocity z u → standardOmega v u = 0) :
    ∃! u : Fin n → ℂ, actualMomentFiberVelocity z u ∧
      ∀ i, z i ≠ 0 → (v - u) i = 0 := by
  classical
  let u : Fin n → ℂ := fun i => if z i = 0 then 0 else v i
  have hz : ∀ i, z i = 0 → u i = 0 := fun i hi => if_pos hi
  have hker := (standardMoment_actualFiber_annihilator z v).1 hv
  have hu : actualMomentFiberVelocity z u := by
    apply (actualMomentFiberVelocity_iff z u).2
    refine ⟨?_, hz⟩
    funext i
    rw [fderiv_standardMoment_at_coordinate]
    by_cases hi : z i = 0
    · simp [hi]
    · rw [show u i = v i from if_neg hi, dot_zero_of_momentKernel hker i, mul_zero]
      rfl
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · intro i hi
    simp [u, hi]
  · intro w hw
    funext i
    by_cases hi : z i = 0
    · rw [actualMomentFiberVelocity_zero_coordinate hw.1 i hi, hz i hi]
    · exact (sub_eq_zero.mp (hw.2 i hi)).symm.trans (if_neg hi).symm

end CannasHarness.NativeDelzant

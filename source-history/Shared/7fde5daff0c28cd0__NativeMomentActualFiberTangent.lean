import CannasHarness.NativeMomentFaceDifferential

noncomputable section
open Filter Topology
open scoped ContDiff

namespace CannasHarness.NativeDelzant

/-- Velocities of actual differentiable curves in the fiber near zero. -/
def actualMomentFiberVelocity {n : ℕ} (z v : Fin n → ℂ) : Prop :=
  ∃ c : ℝ → Fin n → ℂ, c 0 = z ∧ HasDerivAt c v 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), standardMoment (c t) = standardMoment z

theorem actualMomentFiberVelocity_kernel {n : ℕ} {z v : Fin n → ℂ}
    (h : actualMomentFiberVelocity z v) : fderiv ℝ standardMoment z v = 0 := by
  obtain ⟨c, hc, hd, hm⟩ := h
  have ha := (standardMoment_differentiable z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd hc.symm
  have hb : HasDerivAt (fun _ : ℝ => standardMoment z) (fderiv ℝ standardMoment z v) 0 :=
    ha.congr_of_eventuallyEq (hm.mono fun _ ht => ht.symm)
  exact hb.unique (hasDerivAt_const 0 (standardMoment z))

theorem actualMomentFiberVelocity_zero_coordinate {n : ℕ} {z v : Fin n → ℂ}
    (h : actualMomentFiberVelocity z v) (i : Fin n) (hi : z i = 0) : v i = 0 := by
  obtain ⟨c, _, hd, hm⟩ := h
  have hci : ∀ᶠ t in 𝓝 (0 : ℝ), (0 : ℂ) = c t i := by
    filter_upwards [hm] with t ht
    have he := congrFun ht i
    simp [standardMoment, hi, Real.pi_ne_zero] at he
    exact he.symm
  have hdi := (hasDerivAt_pi.mp hd) i
  exact (hdi.congr_of_eventuallyEq hci).unique (hasDerivAt_const 0 0)

theorem standardRotationVelocity_in_actual_fiber {n : ℕ} (z : Fin n → ℂ)
    (a : Fin n → ℝ) : actualMomentFiberVelocity z (standardRotationVelocity a z) := by
  refine ⟨fun t => coordinateRotation (fun i => ((t * a i : ℝ) : AddCircle (1 : ℝ))) z, ?_,
    standardRotationVelocity_actual a z, Filter.Eventually.of_forall ?_⟩
  · funext i
    simp [coordinateRotation]
  · intro t
    exact standardMoment_invariant _ z

/-- The two linear conditions characterize actual curve velocities, also
at singular points, by producing an actual one-parameter orbit curve. -/
theorem actualMomentFiberVelocity_iff {n : ℕ} (z v : Fin n → ℂ) :
    actualMomentFiberVelocity z v ↔
      fderiv ℝ standardMoment z v = 0 ∧ (∀ i, z i = 0 → v i = 0) := by
  refine ⟨fun h => ⟨actualMomentFiberVelocity_kernel h,
    actualMomentFiberVelocity_zero_coordinate h⟩, ?_⟩
  rintro ⟨hker, hzero⟩
  let a : Fin n → ℝ := fun i => coordinateOmega (z i) (v i) /
    (2 * Real.pi * Complex.normSq (z i))
  have he : standardRotationVelocity a z = v := by
    funext i
    by_cases hz : z i = 0
    · simp [standardRotationVelocity, hz, hzero i hz]
    · have hm : Complex.normSq (z i) ≠ 0 := fun h => hz (Complex.normSq_eq_zero.mp h)
      have hπ : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
      have hdot : (z i).re * (v i).re + (z i).im * (v i).im = 0 := by
        have h := congrFun hker i
        rw [fderiv_standardMoment_at_coordinate] at h
        exact (mul_eq_zero.mp h).resolve_left hπ
      have hscale : 2 * Real.pi * a i =
          coordinateOmega (z i) (v i) / Complex.normSq (z i) := by
        dsimp [a]
        field_simp
      unfold standardRotationVelocity
      rw [hscale]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, mul_one, add_zero]
        field_simp
        simp only [coordinateOmega, Complex.normSq_apply]
        linear_combination -(z i).re * hdot
      · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
          zero_add]
        field_simp
        simp only [coordinateOmega, Complex.normSq_apply]
        linear_combination -(z i).im * hdot
  rw [← he]
  exact standardRotationVelocity_in_actual_fiber z a

/-- A zero coordinate admits first-order moment-kernel directions that
cannot be velocities in the genuine fiber. -/
theorem singular_fiber_has_nonintegrable_kernel_velocity {n : ℕ} (z : Fin n → ℂ)
    (i : Fin n) (hi : z i = 0) :
    ∃ v, fderiv ℝ standardMoment z v = 0 ∧ ¬ actualMomentFiberVelocity z v := by
  let v : Fin n → ℂ := fun j => if j = i then 1 else 0
  refine ⟨v, ?_, ?_⟩
  · funext j
    rw [fderiv_standardMoment_at_coordinate]
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [v, hj]
  · intro h
    have he : (1 : ℂ) = 0 := by simpa [v] using actualMomentFiberVelocity_zero_coordinate h i hi
    exact one_ne_zero he

end CannasHarness.NativeDelzant

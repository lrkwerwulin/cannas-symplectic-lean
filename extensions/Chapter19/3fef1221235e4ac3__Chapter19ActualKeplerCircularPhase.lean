import CannasHarness.Chapter19ActualKeplerBalancedCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The exact oriented phase law of the original supplied balanced
Kepler trajectory. Constancy of its actual rotating frame is proved
on the given clock, with no claim of extending the time window. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

noncomputable section
open Set
namespace CannasHarness.Chapter19ActualKeplerCircularPhase
open Chapter19ActualInverseSquarePotential Chapter19ActualKeplerAngularMomentum
  Chapter19ActualKeplerRadialEnergy Chapter19ActualKeplerTurningExtrema
  Chapter19ActualKeplerBalancedCircle

def rotationFrequency (m κ R : ℝ) : ℝ := Real.sqrt ((-κ)/(m*R^3))

theorem rotationFrequency_pos {m κ R : ℝ} (hm : 0 < m) (hκ : κ < 0) (hR : 0 < R) :
    0 < rotationFrequency m κ R :=
  Real.sqrt_pos.2 (div_pos (neg_pos.mpr hκ) (mul_pos hm (pow_pos hR 3)))

theorem rotationFrequency_sq {m κ R : ℝ} (hm : 0 < m) (hκ : κ < 0) (hR : 0 < R) :
    rotationFrequency m κ R ^ 2 = (-κ)/(m*R^3) :=
  Real.sq_sqrt (div_pos (neg_pos.mpr hκ) (mul_pos hm (pow_pos hR 3))).le

private def coord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

/-- Native coordinates of the same original position and momentum; the
phase sign is fixed by q+i p/(mω). -/
def complexPhaseCoordinate (m w : ℝ) (q p : Position) (i : Fin 3) : ℂ :=
  (q i:ℂ) + ((p i/(m*w):ℝ):ℂ)*Complex.I

@[simp] private theorem complexPhaseCoordinate_re (m w : ℝ) (q p : Position) (i : Fin 3) :
    (complexPhaseCoordinate m w q p i).re = q i := by
  simp only [complexPhaseCoordinate, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

@[simp] private theorem complexPhaseCoordinate_im (m w : ℝ) (q p : Position) (i : Fin 3) :
    (complexPhaseCoordinate m w q p i).im = p i/(m*w) := by
  simp only [complexPhaseCoordinate, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

def rotatingClock (w t₀ t : ℝ) : ℂ :=
  Complex.exp (((w*(t-t₀):ℝ):ℂ)*Complex.I)

private theorem rotatingClock_hasDerivAt (w t₀ t : ℝ) :
    HasDerivAt (rotatingClock w t₀) (rotatingClock w t₀ t*((w:ℂ)*Complex.I)) t := by
  have h := ((hasDerivAt_id t).sub_const t₀).const_mul w
  have h' := h.ofReal_comp.mul_const Complex.I
  unfold rotatingClock
  simpa using h'.cexp

theorem actual_complexPhaseCoordinate_hasDerivAt {m κ R : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hR : 0 < R)
    {t : ℝ} (ht : t ∈ s) (htR : ‖q t‖ = R) (i : Fin 3) :
    let w := rotationFrequency m κ R
    HasDerivAt (fun u ↦ complexPhaseCoordinate m w (q u) (p u) i)
      ((-(w:ℂ)*Complex.I)*complexPhaseCoordinate m w (q t) (p t) i) t := by
  let w := rotationFrequency m κ R
  have hm := h.mass_pos.ne'
  have hw := (rotationFrequency_pos h.mass_pos hκ hR).ne'
  have hphase := h.phase_velocity t ht
  have hq := (ContinuousLinearMap.fst ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  have hp := (ContinuousLinearMap.snd ℝ Position Position).hasFDerivAt.comp_hasDerivAt t hphase
  change HasDerivAt q (m⁻¹ • p t) t at hq
  change HasDerivAt p (force κ (q t)) t at hp
  have hQi : HasDerivAt (fun u ↦ q u i) (m⁻¹ * p t i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t hq
  have hPi : HasDerivAt (fun u ↦ p u i) ((κ/R^3) * q t i) t := by
    rw [← htR]
    exact (coord i).hasFDerivAt.comp_hasDerivAt t hp
  have hCoeff : κ/R^3/(m*w) = -w := by
    apply (div_eq_iff (mul_ne_zero hm hw)).mpr
    calc
      κ/R^3 = -(m*w^2) := by
        rw [show w^2 = (-κ)/(m*R^3) from rotationFrequency_sq h.mass_pos hκ hR]
        field_simp [hm,hR.ne']
      _ = (-w)*(m*w) := by ring
  have hPS : HasDerivAt (fun u ↦ p u i/(m*w)) (-w*q t i) t := by
    refine (hPi.div_const (m*w)).congr_deriv ?_
    calc
      _ = (κ/R^3/(m*w))*q t i := by ring
      _ = _ := by rw [hCoeff]
  have hh := hQi.ofReal_comp.add (hPS.ofReal_comp.mul_const Complex.I)
  change HasDerivAt (fun u ↦ complexPhaseCoordinate m w (q u) (p u) i) _ t at hh
  refine hh.congr_deriv ?_
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im]
    field_simp [hm,hw]
  · simp [Complex.mul_re,Complex.mul_im,w]

/-- Exact integrating factor, constant on the unchanged open
preconnected time window of the supplied trajectory. -/
theorem actual_rotating_frame_constant {m κ R : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hR : 0 < R)
    (hs : IsOpen s) (hc : IsPreconnected s) (hRadius : ∀ u ∈ s, ‖q u‖ = R)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) (i : Fin 3) :
    let w := rotationFrequency m κ R
    rotatingClock w t₀ t * complexPhaseCoordinate m w (q t) (p t) i =
      complexPhaseCoordinate m w (q t₀) (p t₀) i := by
  let w := rotationFrequency m κ R
  let f := fun u ↦ rotatingClock w t₀ u * complexPhaseCoordinate m w (q u) (p u) i
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivAt f 0 u := by
    have hh := (rotatingClock_hasDerivAt w t₀ u).mul
      (actual_complexPhaseCoordinate_hasDerivAt h hκ hR hu (hRadius u hu) i)
    exact hh.congr_deriv (by ring)
  have hC := hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (hd _ hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (hd _ hu).deriv) ht ht₀
  change f t = _
  rw [hC]
  simp [f,rotatingClock,w]

private theorem complex_backward_clock (θ : ℝ) :
    Complex.exp (-((θ:ℂ)*Complex.I)) =
      (Real.cos θ:ℂ) - (Real.sin θ:ℂ)*Complex.I := by
  rw [← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    ← Complex.ofReal_cos,← Complex.ofReal_sin,neg_mul,sub_eq_add_neg]

private theorem real_backward_value (θ : ℝ) :
    ((Real.cos θ:ℂ)-(Real.sin θ:ℂ)*Complex.I).re = Real.cos θ := by
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]

private theorem imaginary_backward_value (θ : ℝ) :
    ((Real.cos θ:ℂ)-(Real.sin θ:ℂ)*Complex.I).im = -Real.sin θ := by
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_one,zero_mul,add_zero,zero_sub]

/-- Given a positive constant-radius segment, the native position and
momentum have an exact signed trigonometric law on that segment. -/
theorem actual_circular_rotation {m κ R : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hR : 0 < R)
    (hs : IsOpen s) (hc : IsPreconnected s) (hRadius : ∀ u ∈ s, ‖q u‖ = R)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    let w := rotationFrequency m κ R
    let θ := w*(t-t₀)
    q t = Real.cos θ • q t₀ + (Real.sin θ/(m*w)) • p t₀ ∧
    p t = (-(m*w) * Real.sin θ) • q t₀ + Real.cos θ • p t₀ := by
  let w := rotationFrequency m κ R
  let θ := w*(t-t₀)
  have hmw : m*w ≠ 0 :=
    mul_ne_zero h.mass_pos.ne' (rotationFrequency_pos h.mass_pos hκ hR).ne'
  have he (i : Fin 3) : complexPhaseCoordinate m w (q t) (p t) i =
      ((Real.cos θ:ℂ)-(Real.sin θ:ℂ)*Complex.I) *
        complexPhaseCoordinate m w (q t₀) (p t₀) i := by
    have hh : Complex.exp ((θ:ℂ)*Complex.I)*complexPhaseCoordinate m w (q t) (p t) i =
        complexPhaseCoordinate m w (q t₀) (p t₀) i :=
      actual_rotating_frame_constant h hκ hR hs hc hRadius ht ht₀ i
    calc
      _ = (Complex.exp (-((θ:ℂ)*Complex.I))*Complex.exp ((θ:ℂ)*Complex.I)) *
          complexPhaseCoordinate m w (q t) (p t) i := by
        rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
      _ = _ := by rw [mul_assoc,hh,complex_backward_clock]
  constructor
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    have hi : q t i = Real.cos θ * q t₀ i + Real.sin θ*(p t₀ i/(m*w)) := by
      have hh := congrArg Complex.re (he i)
      simpa only [complexPhaseCoordinate_re,complexPhaseCoordinate_im,Complex.mul_re,
        real_backward_value,imaginary_backward_value,neg_mul,sub_neg_eq_add] using hh
    change q t i = Real.cos θ*q t₀ i + (Real.sin θ/(m*w))*p t₀ i
    rw [hi]
    ring
  · apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    funext i
    have hi : p t i/(m*w) =
        Real.cos θ*(p t₀ i/(m*w)) - Real.sin θ*q t₀ i := by
      have hh := congrArg Complex.im (he i)
      rw [sub_eq_add_neg]
      simpa only [complexPhaseCoordinate_re,complexPhaseCoordinate_im,Complex.mul_im,
        real_backward_value,imaginary_backward_value,neg_mul] using hh
    have hi' := (div_eq_iff hmw).mp hi
    change p t i = (-(m*w)*Real.sin θ)*q t₀ i + Real.cos θ*p t₀ i
    rw [hi',sub_mul,mul_assoc (Real.cos θ) (p t₀ i/(m*w)) (m*w),div_mul_cancel₀ _ hmw]
    ring

/-- Specialize the exact signed phase law to the original admitted
balance path; no new ODE solution or time interval is inferred. -/
theorem actual_balanced_circle_phase {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s)
    (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (hbal : ‖q t₀‖ = circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀)))
    (hz : deriv (fun u ↦ ‖q u‖) t₀ = 0) :
    let R := circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀))
    let w := rotationFrequency m κ R
    let θ := w*(t-t₀)
    q t = Real.cos θ • q t₀ + (Real.sin θ/(m*w)) • p t₀ ∧
    p t = (-(m*w) * Real.sin θ) • q t₀ + Real.cos θ • p t₀ :=
  actual_circular_rotation h hκ (circularBalanceRadius_pos h.mass_pos hκ hL) hs hc
    (fun u hu ↦ (actual_balanced_radial_squares_vanish h hκ hs hc ht₀ hL hbal hz u hu).1) ht ht₀


/-- The two initial vectors in the rotation law are actual orthogonal
equal-radius vectors in the same conserved plane. The second is the
positive rescaling of the actual initial momentum, fixing orientation. -/
theorem actual_balanced_rotation_frame {m κ : ℝ} {s : Set ℝ} {q p : ℝ → Position}
    (h : IsTrajectoryOn m κ s q p) (hκ : κ < 0) (hs : IsOpen s) (hc : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hL : angularMomentum (q t₀) (p t₀) ≠ 0)
    (hbal : ‖q t₀‖ = circularBalanceRadius m κ (angularMomentum (q t₀) (p t₀)))
    (hz : deriv (fun u ↦ ‖q u‖) t₀ = 0) :
    let L := angularMomentum (q t₀) (p t₀)
    let R := circularBalanceRadius m κ L
    let w := rotationFrequency m κ R
    let v := (m*w)⁻¹ • p t₀
    q t₀ ∈ orbitPlane L ∧ v ∈ orbitPlane L ∧
      ‖q t₀‖ = R ∧ ‖v‖ = R ∧ inner ℝ (q t₀) v = 0 := by
  let L := angularMomentum (q t₀) (p t₀)
  let R := circularBalanceRadius m κ L
  let w := rotationFrequency m κ R
  have hR : 0 < R := circularBalanceRadius_pos h.mass_pos hκ hL
  have hw : 0 < w := rotationFrequency_pos h.mass_pos hκ hR
  have hmw : 0 < m*w := mul_pos h.mass_pos hw
  have hD : inner ℝ (q t₀) (p t₀) = 0 := by
    have hh := (actual_radius_hasDerivAt h ht₀).deriv
    rw [hz,radialSpeed,hbal] at hh
    exact (div_eq_zero_iff.mp hh.symm).resolve_right (mul_ne_zero h.mass_pos.ne' hR.ne')
  have hLsq : ‖L‖^2 = -(m*κ)*R := by
    change ‖L‖^2 = -(m*κ)*circularBalanceRadius m κ L
    rw [circularBalanceRadius]
    field_simp [h.mass_pos.ne',hκ.ne]
  have hpNorm : ‖p t₀‖^2 = (m*w)^2 * R^2 := by
    have hh := angularMomentum_norm_sq (q t₀) (p t₀)
    rw [hD,zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero,hbal] at hh
    have hp' : ‖p t₀‖^2 = ‖L‖^2 / R^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hR.ne')).mpr
      rw [mul_comm]
      exact hh.symm
    rw [hp',hLsq,mul_pow]
    have hwsq : w^2 = (-κ)/(m*R^3) :=
      rotationFrequency_sq h.mass_pos hκ hR
    rw [hwsq]
    field_simp [h.mass_pos.ne',hR.ne']
  have hV : ‖(m*w)⁻¹ • p t₀‖ = R := by
    apply (sq_eq_sq₀ (norm_nonneg _) hR.le).mp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hmw),mul_pow,hpNorm]
    field_simp [h.mass_pos.ne',hw.ne']
  have hP := (actual_orbit_lies_in_fixed_plane h hs hc ht₀ hL).2 t₀ ht₀
  refine ⟨hP.1,(orbitPlane L).smul_mem _ hP.2,hbal,hV,?_⟩
  rw [real_inner_smul_right,hD,mul_zero]


#print axioms rotationFrequency_pos
#print axioms actual_complexPhaseCoordinate_hasDerivAt
#print axioms actual_rotating_frame_constant
#print axioms actual_circular_rotation
#print axioms actual_balanced_circle_phase
#print axioms actual_balanced_rotation_frame
end CannasHarness.Chapter19ActualKeplerCircularPhase

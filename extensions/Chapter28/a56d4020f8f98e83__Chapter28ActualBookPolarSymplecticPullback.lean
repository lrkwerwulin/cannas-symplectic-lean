import CannasHarness.Chapter28ActualBookPolarDerivative
import CannasHarness.Chapter28RelativeCornerSymplecticShear
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28RelativeCornerSymplecticShear

/-- Actual dx∧dy in one standard complex coordinate. -/
def complexCoordinateArea (v w : ℂ) : ℝ :=
  v.re*w.im-v.im*w.re

theorem complexCoordinateArea_rotate (b v w : ℂ) (hb : ‖b‖=1) :
    complexCoordinateArea (b*v) (b*w)=complexCoordinateArea v w := by
  have hs : b.re*b.re+b.im*b.im=1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq,hb,one_pow]
  have h : complexCoordinateArea (b*v) (b*w)=
      (b.re*b.re+b.im*b.im)*complexCoordinateArea v w := by
    unfold complexCoordinateArea
    simp only [Complex.mul_re,Complex.mul_im]
    ring
  rw [h,hs,one_mul]

theorem bookPolarScalar_norm (a : ℂ) (p : ℝ×ℝ) (ha : ‖a‖=1) :
    ‖bookPolarScalar a p‖=Real.sqrt p.2 := by
  rw [bookPolarScalar,norm_mul,norm_mul,ha,bookPolarAngularFactor_unit p.1,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),one_mul,one_mul]

/-- Pullback of the actual dx∧dy through the true two-variable
period-one polar derivative. The sign is fixed by ordering coordinates
as (angle, radius squared), and the coefficient is exactly −π. -/
theorem bookPolarScalar_area_pullback (a : ℂ) (p v w : ℝ×ℝ)
    (ha : ‖a‖=1) (hp : 0<p.2) :
    complexCoordinateArea (bookPolarScalarDifferential a p v) (bookPolarScalarDifferential a p w)=
      (-Real.pi)*(w.2*v.1-v.2*w.1) := by
  rw [bookPolarScalarDifferential_apply,bookPolarScalarDifferential_apply]
  have h : ‖a*bookPolarAngularFactor p.1‖=1 := by
    rw [norm_mul,ha,bookPolarAngularFactor_unit,one_mul]
  rw [complexCoordinateArea_rotate _ _ _ h]
  unfold complexCoordinateArea
  simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add]
  have hp' : Real.sqrt p.2≠0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp
  ring

variable {ι : Type} [Fintype ι]
local notation "V" => (ι→ℝ)
local notation "P" => (V×V)
local notation "C" => (ι→ℂ)

/-- Genuine sum-of-coordinate Euclidean symplectic tensor. -/
def complexEuclideanSymplecticTensor (v w : C) : ℝ :=
  ∑i : ι,complexCoordinateArea (v i) (w i)

omit [Fintype ι] in
theorem finiteBookPolar_squared_norm (a : C) (p : P) (i : ι)
    (hA : ‖a i‖=1) (hP : 0≤p.2 i) : ‖finiteBookPolar a p i‖^2=p.2 i := by
  have h := bookPolarScalar_norm (a i) (p.1 i,p.2 i) hA
  change ‖finiteBookPolar a p i‖=Real.sqrt (p.2 i) at h
  rw [h,Real.sq_sqrt hP]

/-- Literal actual native pullback of the Euclidean symplectic form
on every positive coordinate. The real canonical form has the same
factor for all fixed unit anchors, so it cancels in the comparison. -/
theorem finiteBookPolar_actual_pullback (a : C) (p v w : P) (hA : ∀i,‖a i‖=1)
    (hP : ∀i,0<p.2 i) :
    complexEuclideanSymplecticTensor (finiteBookPolarDifferential a p v)
      (finiteBookPolarDifferential a p w)=(-Real.pi)*cornerCanonicalTensor v w := by
  unfold complexEuclideanSymplecticTensor cornerCanonicalTensor cornerDot
  calc
    _ = ∑i : ι,(-Real.pi)*(w.2 i*v.1 i-v.2 i*w.1 i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [finiteBookPolarDifferential_apply,finiteBookPolarDifferential_apply]
      exact bookPolarScalar_area_pullback (a i) (p.1 i,p.2 i) (v.1 i,v.2 i) (w.1 i,w.2 i) (hA i) (hP i)
    _ = _ := by rw [←Finset.mul_sum,Finset.sum_sub_distrib]
end CannasHarness.Chapter28ActualBookPolarSymplecticPullback

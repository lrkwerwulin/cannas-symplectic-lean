import CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28ActualBookPolarInverseTangent
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase

theorem bookPolarScalar_literal_inverse (z : ℂ) :
    bookPolarScalar 1 (Complex.arg z/(2*Real.pi),‖z‖^2)=z := by
  have hp : 2*Real.pi*(Complex.arg z/(2*Real.pi))=Complex.arg z := by
    have h : 2*Real.pi≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    field_simp
  unfold bookPolarScalar bookPolarAngularFactor
  dsimp only [Prod.fst,Prod.snd]
  rw [Circle.coe_exp,hp,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg z),one_mul,mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Right inverse of the literal real polar differential for a
genuine positive radius and unit anchor. -/
theorem bookPolarScalarDifferential_right_inverse (a z : ℂ) (p : ℝ×ℝ)
    (ha : ‖a‖=1) (hp : 0<p.2) :
    let b := a*bookPolarAngularFactor p.1
    let u := b⁻¹*z
    bookPolarScalarDifferential a p
        (u.im/(2*Real.pi*Real.sqrt p.2), (2*Real.sqrt p.2)*u.re)=z := by
  dsimp only
  let b := a*bookPolarAngularFactor p.1
  let u := b⁻¹*z
  have hR : Real.sqrt p.2≠0 := (Real.sqrt_pos.mpr hp).ne'
  have hKR : 2*Real.sqrt p.2≠0 := mul_ne_zero (by norm_num) hR
  have hKI : 2*Real.pi*Real.sqrt p.2≠0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hR
  have hr : (2*Real.sqrt p.2)*u.re/(2*Real.sqrt p.2)=u.re := by field_simp
  have hi : 2*Real.pi*Real.sqrt p.2*(u.im/(2*Real.pi*Real.sqrt p.2))=u.im := by field_simp
  have hb : b≠0 := by
    have h : ‖b‖=1 := by rw [show b=a*bookPolarAngularFactor p.1 from rfl,norm_mul,ha,bookPolarAngularFactor_unit,one_mul]
    intro hn
    rw [hn,norm_zero] at h
    exact zero_ne_one h
  rw [bookPolarScalarDifferential_apply]
  change b * ((((2*Real.sqrt p.2)*u.re/(2*Real.sqrt p.2):ℝ):ℂ) +
    ((2*Real.pi*Real.sqrt p.2*(u.im/(2*Real.pi*Real.sqrt p.2)):ℝ):ℂ)*Complex.I)=z
  rw [hr,hi,Complex.re_add_im]
  change b*(b⁻¹*z)=z
  rw [←mul_assoc,mul_inv_cancel₀ hb,one_mul]

variable {ι : Type}
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

/-- Actual coordinates of the positive polar preimage (values also
defined at zero, where no tangent inverse is claimed). -/
def finiteBookPolarValueInverse (z : C) : P :=
  (fun i↦Complex.arg (z i)/(2*Real.pi),actualComplexMomentRadii z)

theorem finiteBookPolar_right_inverse :
    Function.RightInverse (finiteBookPolarValueInverse (ι:=ι)) (finiteBookPolar (fun _↦(1:ℂ))) :=
  fun z↦funext (fun i↦bookPolarScalar_literal_inverse (z i))

/-- Actual real tangent preimage recovered coordinate by coordinate
without any polar derivative bijectivity assumption. -/
def finiteBookPolarTangentInverse (a : C) (p : P) (z : C) : P :=
  let u := fun i↦(a i*bookPolarAngularFactor (p.1 i))⁻¹*z i
  (fun i↦(u i).im/(2*Real.pi*Real.sqrt (p.2 i)),fun i↦(2*Real.sqrt (p.2 i))*(u i).re)

theorem finiteBookPolarDifferential_right_inverse (a : C) (p : P)
    (ha : ∀i,‖a i‖=1) (hp : ∀i,0<p.2 i) :
    Function.RightInverse (finiteBookPolarTangentInverse a p) (finiteBookPolarDifferential a p) := by
  intro z
  funext i
  rw [finiteBookPolarDifferential_apply]
  exact bookPolarScalarDifferential_right_inverse (a i) (z i) (p.1 i,p.2 i) (ha i) (hp i)

theorem finiteBookPolarDifferential_surjective (a : C) (p : P)
    (ha : ∀i,‖a i‖=1) (hp : ∀i,0<p.2 i) :
    Function.Surjective (finiteBookPolarDifferential a p) :=
  (finiteBookPolarDifferential_right_inverse a p ha hp).surjective
end CannasHarness.Chapter28ActualBookPolarInverseTangent

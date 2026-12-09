import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Inverse-square force
Cannas da Silva §19.1, physical PDF 121:b017–b018.
The formula is on punctured Euclidean three-space. The printed constant
is signed: an attractive force has negative constant in this convention. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace CannasHarness.Smooth.Ch19Gravity

abbrev Position := EuclideanSpace ℝ (Fin 3)

/-- The printed gravitational potential, on the domain excluding zero. -/
def potential (c : ℝ) (x : Position) : ℝ := c / ‖x‖

/-- The radial force whose strength scales as inverse distance squared. -/
def force (c : ℝ) (x : Position) : Position := (c / ‖x‖ ^ 3) • x

/-- The Fréchet derivative paired with arbitrary displacement agrees
with the negative Euclidean force covector. -/
theorem potential_hasFDerivAt (c : ℝ) {x : Position} (hx : x ≠ 0) :
    HasFDerivAt (potential c) (-(innerSL ℝ (force c x))) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ hr
  have hn : HasFDerivAt (fun y : Position ↦ ‖y‖)
      ((1 / ‖x‖) • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hsq
    rw [show (fun y : Position ↦ √(‖y‖ ^ 2)) = (fun y ↦ ‖y‖) from
      funext (fun y ↦ Real.sqrt_sq (norm_nonneg y))] at h
    rw [Real.sqrt_sq (norm_nonneg x)] at h
    rw [show (1 / (2 * ‖x‖) : ℝ) • (2 • innerSL ℝ x) =
      (1 / ‖x‖) • innerSL ℝ x by
      ext v
      simp [two_smul]
      field_simp
      ring] at h
    exact h
  have h := ((hasDerivAt_inv hr).comp_hasFDerivAt x hn).const_mul c
  rw [show (fun y : Position ↦ c * ((fun z : ℝ ↦ z⁻¹) ∘ norm) y) = potential c from
    funext (fun y ↦ (div_eq_mul_inv c ‖y‖).symm)] at h
  rw [show c • -(‖x‖ ^ 2)⁻¹ • (1 / ‖x‖) • innerSL ℝ x =
      -(innerSL ℝ (force c x)) by
    ext v
    simp [force]
    field_simp] at h
  exact h

/-- The magnitude obeys the inverse-square scaling. -/
theorem norm_force (c : ℝ) {x : Position} (hx : x ≠ 0) :
    ‖force c x‖ = |c| / ‖x‖ ^ 2 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [force, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hr _)]
  field_simp

/-- Away from collision, the potential equation tested on all
directions is exactly Newton's equation with the radial force. -/
theorem newton_iff_potential (c m : ℝ) {x a : Position} (hx : x ≠ 0) :
    (∀ v : Position, innerSL ℝ (m • a) v = -fderiv ℝ (potential c) x v) ↔
      m • a = force c x := by
  rw [(potential_hasFDerivAt c hx).fderiv]
  simp only [neg_apply, neg_neg]
  constructor
  · intro h
    apply sub_eq_zero.mp
    have hh := h (m • a - force c x)
    change @inner ℝ Position _ (m • a) (m • a - force c x) =
      @inner ℝ Position _ (force c x) (m • a - force c x) at hh
    have hz : @inner ℝ Position _ (m • a - force c x) (m • a - force c x) = 0 := by
      rw [inner_sub_left, hh, sub_self]
    exact inner_self_eq_zero.mp hz
  · intro h v
    rw [h]

#print axioms potential
#print axioms force
#print axioms potential_hasFDerivAt
#print axioms norm_force
#print axioms newton_iff_potential
end CannasHarness.Smooth.Ch19Gravity

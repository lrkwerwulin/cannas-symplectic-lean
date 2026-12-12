import CannasHarness.Chapter05NativeWindingAndVariation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The actual angular direction of a nonzero vector in the literal
real plane, with the positive period-one unit-circle convention.
Negating a displacement adds exactly one half-turn. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativePlaneDisplacementAngle
open Set Function Topology unitInterval
open Ch05NativeRelativeAngleLift Ch05NativeWindingAndVariation

abbrev VectorPlane := ℝ × ℝ
abbrev PuncturedPlane := {v : VectorPlane // v ≠ 0}

def planeComplex : VectorPlane ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm

def turnCircleHomeomorph : TurnCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero

def halfTurn : TurnCircle := ((1 / 2 : ℝ) : TurnCircle)

private theorem planeComplex_nonzero (v : PuncturedPlane) : planeComplex v.1 ≠ 0 :=
  fun h => v.2 (planeComplex.injective (h.trans (map_zero planeComplex).symm))

def unitDirection (v : PuncturedPlane) : Circle :=
  ⟨planeComplex v.1 / ((‖planeComplex v.1‖ : ℝ) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (planeComplex_nonzero v))]⟩

def negativeVector (v : PuncturedPlane) : PuncturedPlane :=
  ⟨-v.1, neg_ne_zero.mpr v.2⟩

theorem continuous_unitDirection : Continuous unitDirection := by
  have h : Continuous (fun v : PuncturedPlane => planeComplex v.1) :=
    planeComplex.continuous.comp continuous_subtype_val
  have hD : Continuous (fun v : PuncturedPlane => ((‖planeComplex v.1‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp h.norm
  exact (h.div hD (fun v => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (planeComplex_nonzero v)))).subtype_mk _

theorem unitDirection_neg (v : PuncturedPlane) : unitDirection (negativeVector v) = -unitDirection v := by
  apply Circle.ext
  change planeComplex (-v.1) / ((‖planeComplex (-v.1)‖ : ℝ) : ℂ) =
    -(planeComplex v.1 / ((‖planeComplex v.1‖ : ℝ) : ℂ))
  rw [map_neg, norm_neg, neg_div]

private theorem turnCircleHomeomorph_add (a b : TurnCircle) :
    turnCircleHomeomorph (a + b) = turnCircleHomeomorph a * turnCircleHomeomorph b := by
  simp only [turnCircleHomeomorph, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]

@[simp] theorem turnCircleHomeomorph_zero : turnCircleHomeomorph 0 = 1 := by
  simp [turnCircleHomeomorph, AddCircle.homeomorphCircle_apply]

theorem turnCircleHomeomorph_half : turnCircleHomeomorph halfTurn = -1 := by
  apply Circle.ext
  rw [turnCircleHomeomorph, halfTurn, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    show 2 * Real.pi / (1 : ℝ) * (1 / 2 : ℝ) = Real.pi by ring,
    Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one]

theorem halfTurn_ne_zero : halfTurn ≠ 0 := by
  intro h
  have he := congrArg (fun a : TurnCircle => (turnCircleHomeomorph a : ℂ)) h
  rw [turnCircleHomeomorph_half, turnCircleHomeomorph_zero, Circle.coe_neg, Circle.coe_one] at he
  norm_num at he

def planeAngle : C(PuncturedPlane, TurnCircle) :=
  ⟨fun v => turnCircleHomeomorph.symm (unitDirection v),
    turnCircleHomeomorph.symm.continuous.comp continuous_unitDirection⟩

theorem planeAngle_neg (v : PuncturedPlane) :
    planeAngle (negativeVector v) = planeAngle v + halfTurn := by
  apply turnCircleHomeomorph.injective
  rw [turnCircleHomeomorph_add, turnCircleHomeomorph_half]
  change turnCircleHomeomorph (turnCircleHomeomorph.symm (unitDirection (negativeVector v))) =
    turnCircleHomeomorph (turnCircleHomeomorph.symm (unitDirection v)) * -1
  rw [turnCircleHomeomorph.apply_symm_apply, turnCircleHomeomorph.apply_symm_apply, unitDirection_neg]
  apply Circle.ext
  rw [Circle.coe_neg, Circle.coe_mul, Circle.coe_neg, Circle.coe_one, mul_neg_one]

def vectorBetween (x y : VectorPlane) (hne : y ≠ x) : PuncturedPlane :=
  ⟨y - x, sub_ne_zero.mpr hne⟩

theorem vectorBetween_reverse (x y : VectorPlane) (hne : y ≠ x) :
    vectorBetween y x hne.symm = negativeVector (vectorBetween x y hne) := by
  apply Subtype.ext
  change x - y = -(y - x)
  abel

theorem planeAngle_reverse (x y : VectorPlane) (hne : y ≠ x) :
    planeAngle (vectorBetween y x hne.symm) = planeAngle (vectorBetween x y hne) + halfTurn :=
  (congrArg planeAngle (vectorBetween_reverse x y hne)).trans (planeAngle_neg _)

def standardTurn : C(I, TurnCircle) :=
  ⟨fun t => ((t : ℝ) : TurnCircle), (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val⟩

theorem standardTurn_closed : standardTurn 0 = standardTurn 1 := (AddCircle.coe_period (1 : ℝ)).symm

theorem standardTurn_winding_one : nativeWinding standardTurn standardTurn_closed = 1 := by
  let L : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hl : L = relativePathAngle standardTurn :=
    relativePathAngle_unique _ L rfl (by intro s; change ((s : ℝ) : TurnCircle) = _; simp [standardTurn])
  have hv : angularVariation standardTurn = 1 := (congrArg (fun H : C(I, ℝ) => H 1) hl).symm
  have h : (nativeWinding standardTurn standardTurn_closed : ℝ) = 1 :=
    (nativeWinding_cast _ _).trans hv
  exact_mod_cast h

theorem standardTurn_is_actual_positive_round_direction (t : I) :
    turnCircleHomeomorph (standardTurn t) = Circle.exp (2 * Real.pi * (t : ℝ)) := by
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero ((t : ℝ) : TurnCircle) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

#print axioms continuous_unitDirection
#print axioms planeAngle_reverse
#print axioms halfTurn_ne_zero
#print axioms standardTurn_winding_one
#print axioms standardTurn_is_actual_positive_round_direction
end CannasHarness.Ch05NativePlaneDisplacementAngle

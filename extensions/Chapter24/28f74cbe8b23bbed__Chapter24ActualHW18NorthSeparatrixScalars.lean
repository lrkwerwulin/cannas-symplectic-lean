import CannasHarness.Chapter24ActualHW18AxisCoordinates
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exact scalar meridional separatrix of the inverted spherical
pendulum. The time domain is the open past half-line, so the height
coordinate is never used at a pole. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function
namespace CannasHarness.Smooth.Ch24HW18

def northSeparatrixX (t : ℝ) : ℝ := (Real.exp t)^2

def northSeparatrixHeight (t : ℝ) : ℝ :=
  let x := northSeparatrixX t
  1-8*x/(1+x)^2

def northSeparatrixCoheight (t : ℝ) : ℝ :=
  (-(1+northSeparatrixX t))/(1-northSeparatrixX t)

theorem northSeparatrixX_pos (t : ℝ) : 0 < northSeparatrixX t :=
  pow_pos (Real.exp_pos t) _

theorem northSeparatrixX_lt_one {t : ℝ} (ht : t < 0) : northSeparatrixX t < 1 := by
  have h : Real.exp t < 1 := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr ht
  have h₁ : 0 < 1 - Real.exp t := sub_pos.mpr h
  have h₂ : 0 < 1 + Real.exp t := by positivity
  change Real.exp t^2 < 1
  nlinarith only [mul_pos h₁ h₂]

theorem northSeparatrixHeight_bounds {t : ℝ} (ht : t < 0) :
    -1 < northSeparatrixHeight t ∧ northSeparatrixHeight t < 1 := by
  let x := northSeparatrixX t
  have hp : 0 < x := northSeparatrixX_pos t
  have hm : 0 < 1-x := sub_pos.2 (northSeparatrixX_lt_one ht)
  have hD : 0 < (1+x)^2 := by positivity
  change -1 < 1-8*x/(1+x)^2 ∧ 1-8*x/(1+x)^2 < 1
  constructor
  · have hh : 8*x/(1+x)^2 < 2 := by
      apply (div_lt_iff₀ hD).2
      nlinarith only [sq_pos_of_pos hm]
    linarith
  · have hh : 0 < 8*x/(1+x)^2 := div_pos (by positivity) hD
    linarith

theorem northSeparatrixX_hasDerivAt (t : ℝ) :
    HasDerivAt northSeparatrixX (2*northSeparatrixX t) t := by
  refine ((Real.hasDerivAt_exp t).pow 2).congr_deriv ?_
  simp only [northSeparatrixX,Nat.reduceSub,pow_one,Nat.cast_ofNat]
  ring

theorem northSeparatrixHeight_hasDerivAt {t : ℝ} (ht : t < 0) :
    HasDerivAt northSeparatrixHeight ((1-northSeparatrixHeight t^2)*northSeparatrixCoheight t) t := by
  let x := northSeparatrixX t
  have hx : 0 < x := northSeparatrixX_pos t
  have hp : 0 < 1+x := by positivity
  have hm : 0 < 1-x := sub_pos.2 (northSeparatrixX_lt_one ht)
  have hu := northSeparatrixX_hasDerivAt t
  have hD : HasDerivAt (fun r => (1+northSeparatrixX r)^2) (4*(1+x)*x) t := by
    refine ((hu.const_add (1 : ℝ)).pow 2).congr_deriv ?_
    simp only [x,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    ring
  have hz := (((hu.const_mul (8 : ℝ)).div hD (pow_ne_zero 2 hp.ne')).const_sub (1 : ℝ))
  refine hz.congr_deriv ?_
  change -((8*(2*x)*(1+x)^2-(8*x)*(4*(1+x)*x))/((1+x)^2)^2) =
    (1-(1-8*x/(1+x)^2)^2)*(-(1+x)/(1-x))
  field_simp [hp.ne',hm.ne']
  ring

theorem northSeparatrixCoheight_hasDerivAt {t : ℝ} (ht : t < 0) :
    HasDerivAt northSeparatrixCoheight (northSeparatrixHeight t*northSeparatrixCoheight t^2-1) t := by
  let x := northSeparatrixX t
  have hx : 0 < x := northSeparatrixX_pos t
  have hp : 0 < 1+x := by positivity
  have hm : 0 < 1-x := sub_pos.2 (northSeparatrixX_lt_one ht)
  have hu := northSeparatrixX_hasDerivAt t
  have hz := ((hu.const_add (1 : ℝ)).neg.div (hu.const_sub (1 : ℝ)) hm.ne')
  refine hz.congr_deriv ?_
  change ((-(2*x))*(1-x)-(-(1+x))*(-(2*x)))/(1-x)^2 =
    (1-8*x/(1+x)^2)*(-(1+x)/(1-x))^2-1
  field_simp [hp.ne',hm.ne']
  ring

theorem northSeparatrixHeight_contDiff : ContDiff ℝ ∞ northSeparatrixHeight := by
  have hX : ContDiff ℝ ∞ northSeparatrixX := Real.contDiff_exp.pow 2
  have hD : ContDiff ℝ ∞ (fun t => (1+northSeparatrixX t)^2) := (contDiff_const.add hX).pow 2
  exact contDiff_const.sub ((contDiff_const.mul hX).div hD fun t => by
    have hh := northSeparatrixX_pos t
    positivity)

theorem northSeparatrix_scalars_tendsto :
    Tendsto northSeparatrixHeight atBot (𝓝 1) ∧
    Tendsto northSeparatrixCoheight atBot (𝓝 (-1)) := by
  have hx : Tendsto northSeparatrixX atBot (𝓝 0) := by
    change Tendsto (fun t : ℝ => (Real.exp t)^2) atBot (𝓝 0)
    simpa only [northSeparatrixX,zero_pow (by decide : (2 : ℕ) ≠ 0)] using Real.tendsto_exp_atBot.pow 2
  have hP := (tendsto_const_nhds (x := (1 : ℝ))).add hx
  have hM := (tendsto_const_nhds (x := (1 : ℝ))).sub hx
  have hh := (tendsto_const_nhds (x := (8 : ℝ))).mul hx
  have hz := (tendsto_const_nhds (x := (1 : ℝ))).sub (hh.div (hP.pow 2) (by norm_num))
  have hk := hP.neg.div hM (by norm_num)
  change Tendsto northSeparatrixHeight atBot (𝓝 (1-(8*0)/(1+0)^2)) at hz
  change Tendsto northSeparatrixCoheight atBot (𝓝 ((-(1+0))/(1-0))) at hk
  constructor
  · simpa using hz
  · simpa using hk

theorem northSeparatrixHeight_lt_one (t : ℝ) :
    northSeparatrixHeight t < 1 := by
  have hx := northSeparatrixX_pos t
  change 1-8*northSeparatrixX t/(1+northSeparatrixX t)^2 < 1
  have hh : 0 < 8*northSeparatrixX t/(1+northSeparatrixX t)^2 := by positivity
  linarith

#print axioms northSeparatrixHeight_bounds
#print axioms northSeparatrixHeight_hasDerivAt
#print axioms northSeparatrixCoheight_hasDerivAt
#print axioms northSeparatrix_scalars_tendsto
end CannasHarness.Smooth.Ch24HW18

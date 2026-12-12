import CannasHarness.Chapter11HoferNativeSupremumEnergy
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A genuine smooth Hofer cutoff with a slow enough derivative
to dominate the square of the derivative of an unbounded angular
coordinate transform. No coercivity constant is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2450000
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11HoferEnergy

private def angRad (x : ℝ) : ℝ := Real.sqrt (x^2+1)
private def angPos (x : ℝ) : ℝ := x+angRad x
private def angDen (x : ℝ) : ℝ := Real.sqrt (1+angPos x)
private def angCut (x : ℝ) : ℝ := 1-(angDen x)⁻¹

private theorem angRad_pos (x : ℝ) : 0<angRad x :=
  Real.sqrt_pos.mpr (by positivity)

private theorem angRad_sq (x : ℝ) : (angRad x)^2=x^2+1 :=
  Real.sq_sqrt (by positivity)

private theorem angPos_pos (x : ℝ) : 0<angPos x := by
  have h : |x|<angRad x := by
    apply (sq_lt_sq₀ (abs_nonneg _) (angRad_pos x).le).mp
    rw [sq_abs,angRad_sq]
    linarith
  have hn := (neg_le_abs x).trans_lt h
  change 0<x+angRad x
  linarith

private theorem angDen_pos (x : ℝ) : 0<angDen x :=
  Real.sqrt_pos.mpr (by have h:=angPos_pos x; positivity)

private theorem angDen_sq (x : ℝ) : (angDen x)^2=1+angPos x :=
  Real.sq_sqrt (by have h:=angPos_pos x; positivity)

private theorem angCut_smooth : ContDiff ℝ ∞ angCut := by
  have hR : ContDiff ℝ ∞ angRad :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x=>by positivity)
  have hP : ContDiff ℝ ∞ angPos := contDiff_id.add hR
  have hD : ContDiff ℝ ∞ angDen :=
    (contDiff_const.add hP).sqrt (fun x=>by have h:=angPos_pos x; positivity)
  exact contDiff_const.sub (hD.inv (fun x=>(angDen_pos x).ne'))

private theorem angCut_hasDerivAt (x : ℝ) :
    HasDerivAt angCut ((1+x/angRad x)/(2*(angDen x)^3)) x := by
  have hX0 : 0<x^2+1 := by positivity
  have hG : HasDerivAt (fun t : ℝ=>t^2+1) (2*x) x := by
    have hh : HasDerivAt (fun t : ℝ=>t) 1 x := hasDerivAt_id x
    have h : HasDerivAt (fun t : ℝ=>t*t+1) (1*x+x*1) x := (hh.mul hh).add_const (1:ℝ)
    simpa only [pow_two,one_mul,mul_one,two_mul] using h
  have hR' : HasDerivAt angRad (x/angRad x) x := by
    have h := hG.sqrt hX0.ne'
    have he : (2*x)/(2*angRad x)=x/angRad x := by ring
    exact he ▸ h
  have hP' : HasDerivAt angPos (1+x/angRad x) x := (hasDerivAt_id x).add hR'
  have hB : 0<1+angPos x := by have h:=angPos_pos x; positivity
  have hD : HasDerivAt angDen ((1+x/angRad x)/(2*angDen x)) x :=
    (hP'.const_add 1).sqrt hB.ne'
  have hInv := (hD.inv (angDen_pos x).ne').const_sub (1:ℝ)
  have he : -(-((1+x/angRad x)/(2*angDen x))/(angDen x)^2) =
      (1+x/angRad x)/(2*(angDen x)^3) := by ring
  rw [←he]
  exact hInv

private theorem angCut_deriv_nonneg (x : ℝ) : 0≤deriv angCut x := by
  rw [(angCut_hasDerivAt x).deriv]
  have h := div_pos (angPos_pos x) (angRad_pos x)
  have he : 1+x/angRad x=angPos x/angRad x := by
    unfold angPos
    rw [add_div,div_self (angRad_pos x).ne',add_comm]
  rw [he]
  exact div_nonneg h.le (by have hh:=angDen_pos x; positivity)

/-- Algebraic slow-tail cutoff. The derivative does not decay so
fast as to control only a bounded transform of a. -/
def nativePowerTailHoferCutoff : AdmissibleHoferCutoff where
  toFun := angCut
  smooth := angCut_smooth
  lower := fun x=>by
    have hK : 1≤angDen x := Real.one_le_sqrt.mpr (by have h:=angPos_pos x; linarith)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hK)
  upper := fun x=>sub_le_self _ (inv_nonneg.mpr (angDen_pos x).le)
  deriv_nonneg := angCut_deriv_nonneg

/-- Unbounded transform x↦x^(1/4) on the positive real axis. -/
def nativeFourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem nativeFourthRoot_continuous : Continuous nativeFourthRoot :=
  Real.continuous_sqrt.comp Real.continuous_sqrt

theorem nativeFourthRoot_nonneg (x : ℝ) : 0≤nativeFourthRoot x := Real.sqrt_nonneg _

theorem nativeFourthRoot_pos {x : ℝ} (hx : 0<x) : 0<nativeFourthRoot x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

theorem nativeFourthRoot_pow_four {x : ℝ} (hx : 0≤x) : (nativeFourthRoot x)^4=x := by
  unfold nativeFourthRoot
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hx]

theorem nativeFourthRoot_div {x : ℝ} (hx : 0≤x) (y : ℝ) :
    nativeFourthRoot (x/y)=nativeFourthRoot x/nativeFourthRoot y := by
  simp only [nativeFourthRoot,Real.sqrt_div hx,Real.sqrt_div (Real.sqrt_nonneg x)]

theorem nativeFourthRoot_hasDerivAt (x : ℝ) (hx : 0<x) :
    HasDerivAt nativeFourthRoot (1/(4*Real.sqrt x*nativeFourthRoot x)) x := by
  have h := (((hasDerivAt_id x).sqrt hx.ne').sqrt (Real.sqrt_pos.mpr hx).ne')
  convert h using 1
  · rfl
  · dsimp [id,nativeFourthRoot]
    ring

/-- Quantitative derivative bound for the unbounded positive
transform by the derivative of an actual admissible cutoff. -/
theorem nativeFourthRoot_deriv_sq_le_actual_cutoff (x : ℝ) (hx : 1≤x) :
    (deriv nativeFourthRoot x)^2≤deriv nativePowerTailHoferCutoff.toFun x := by
  have hx0 : 0<x := zero_lt_one.trans_le hx
  let p := Real.sqrt x
  let q := nativeFourthRoot x
  let d := angRad x
  let k := angDen x
  have hp : 0<p := Real.sqrt_pos.mpr hx0
  have hq : 0<q := nativeFourthRoot_pos hx0
  have hd : 0<d := angRad_pos x
  have hk : 0<k := angDen_pos x
  have hp2 : p^2=x := Real.sq_sqrt hx0.le
  have hq2 : q^2=p := Real.sq_sqrt hp.le
  have hd2 : d^2=x^2+1 := angRad_sq x
  have hk2 : k^2=1+x+d := by
    change (angDen x)^2=1+x+angRad x
    rw [angDen_sq,angPos]
    ring
  have hd_le : d≤2*x := by
    apply (sq_le_sq₀ hd.le (by positivity)).mp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx0.le]
  have hk_le : k≤2*p := by
    apply (sq_le_sq₀ hk.le (by positivity)).mp
    nlinarith
  have hCub : 2*k^3≤16*x*p := by
    calc
      _≤2*(2*p)^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hk_le 3) (by norm_num)
      _=16*p^2*p := by ring
      _=_ := by rw [hp2]
  have hPow : (4*p*q)^2=16*x*p := by
    calc
      _=16*p^2*q^2 := by ring
      _=_ := by rw [hp2,hq2]
  rw [(nativeFourthRoot_hasDerivAt x hx0).deriv]
  change (1/(4*p*q))^2≤deriv angCut x
  rw [(angCut_hasDerivAt x).deriv,div_pow,one_pow,hPow]
  change 1/(16*x*p)≤(1+x/d)/(2*k^3)
  have hDen : 0<2*k^3 := by positivity
  exact (one_div_le_one_div_of_le hDen hCub).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hx0.le hd.le)) hDen.le)

#print axioms nativeFourthRoot_pow_four
#print axioms nativeFourthRoot_hasDerivAt
#print axioms nativeFourthRoot_deriv_sq_le_actual_cutoff
end CannasHarness.Smooth.Ch11HoferEnergy

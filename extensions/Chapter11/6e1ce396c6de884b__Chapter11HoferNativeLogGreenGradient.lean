import CannasHarness.Chapter11HoferNativeFirstPolarMode
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact unit-disk logarithmic Green gradient in actual Cartesian
coordinates. The integrable radial correction is proved using the
first polar mode and an endpoint limit, without differentiating a
singular convolution or assuming a Green representation theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativeDiskLogGreenRadial (r : ℝ) : ℝ :=
  (Real.log r+(1-r^2)/2)/(2*π)

/-- The actual logarithmic derivative and its normalized radial
area weight. This weight is the nonsingular coefficient in the
Green-gradient formula below. -/
private theorem native_square_hasDerivAt (r : ℝ) : HasDerivAt (fun x : ℝ=>x^2) (2*r) r := by
  have h : HasDerivAt (fun x : ℝ=>x*x) (1*r+r*1) r := (hasDerivAt_id r).mul (hasDerivAt_id r)
  simpa only [pow_two,one_mul,mul_one,two_mul] using h

theorem native_disk_log_green_radial_derivative (r : ℝ) (hr : 0<r) :
    HasDerivAt nativeDiskLogGreenRadial ((r⁻¹-r)/(2*π)) r ∧
      r*((r⁻¹-r)/(2*π))=(1-r^2)/(2*π) := by
  have hp := native_square_hasDerivAt r
  have hP := ((hasDerivAt_const r (1:ℝ)).sub hp).div_const 2
  have h := ((Real.hasDerivAt_log hr.ne').add hP).div_const (2*π)
  constructor
  · have hh : (r⁻¹+(0-2*r)/2)/(2*π)=(r⁻¹-r)/(2*π) := by ring
    exact hh ▸ h
  · field_simp [hr.ne']

private theorem native_firstModeWeight_integral_zero (c d : ℝ) :
    (∫ θ in (-π)..π,nativeFirstModeWeight c d θ)=0 := by
  have hC := (Real.continuous_cos.const_mul c).intervalIntegrable (μ:=volume) (-π) π
  have hS := (Real.continuous_sin.const_mul d).intervalIntegrable (μ:=volume) (-π) π
  unfold nativeFirstModeWeight
  rw [intervalIntegral.integral_add hC hS,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp [integral_cos,integral_sin,Real.sin_neg,Real.cos_neg]

theorem native_first_mode_zero_radius (f : P→ℝ) (s t c d : ℝ) :
    nativePolarFirstMode f s t c d 0=0 := by
  calc
    _=(∫ θ in (-π)..π,f (s,t)*nativeFirstModeWeight c d θ) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [nativePolarPoint,zero_mul,add_zero]
      exact mul_comm _ _
    _=_:=by rw [intervalIntegral.integral_const_mul,native_firstModeWeight_integral_zero,mul_zero]

theorem native_first_mode_radial_zero_radius (f : P→ℝ) (s t c d : ℝ) :
    nativePolarFirstModeRadialJet f s t c d 0 =
      π*(c*nativeCylinderPartial f domainS (s,t)+d*nativeCylinderPartial f domainT (s,t)) := by
  let A := nativeCylinderPartial f domainS (s,t)
  let B := nativeCylinderPartial f domainT (s,t)
  have hI (g : ℝ→ℝ) (hg : Continuous g) : IntervalIntegrable g volume (-π) π := hg.intervalIntegrable _ _
  have hC : IntervalIntegrable (fun θ : ℝ=>(c*A)*Real.cos θ^2) volume (-π) π := hI _ (by fun_prop)
  have hM : IntervalIntegrable (fun θ : ℝ=>(c*B+d*A)*(Real.sin θ*Real.cos θ)) volume (-π) π := hI _ (by fun_prop)
  have hS : IntervalIntegrable (fun θ : ℝ=>(d*B)*Real.sin θ^2) volume (-π) π := hI _ (by fun_prop)
  have hCC : (∫ θ in (-π)..π,Real.cos θ^2)=π := by
    rw [integral_cos_sq,Real.sin_pi,Real.sin_neg,Real.sin_pi]
    ring
  have hSS : (∫ θ in (-π)..π,Real.sin θ^2)=π := by
    rw [integral_sin_sq,Real.sin_pi,Real.sin_neg,Real.sin_pi]
    ring
  have hMS : (∫ θ in (-π)..π,Real.sin θ*Real.cos θ)=0 := by
    rw [integral_sin_mul_cos₁,Real.sin_pi,Real.sin_neg,Real.sin_pi]
    ring
  calc
    _=(∫ θ in (-π)..π,(c*A)*Real.cos θ^2+ (c*B+d*A)*(Real.sin θ*Real.cos θ)+(d*B)*Real.sin θ^2) := by
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [nativeFirstModeWeight,nativePolarRadialJet,nativePolarPoint,zero_mul,add_zero,A,B]
      ring
    _=_ := by
      rw [intervalIntegral.integral_add (hC.add hM) hS,intervalIntegral.integral_add hC hM,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        hCC,hSS,hMS]
      ring

/-- Exact gradient value from an outer circle first mode and the
true radial logarithmic Green correction of the Laplacian. -/
theorem native_disk_log_green_gradient_formula (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d : ℝ) (hs : 1<s) :
    π*(c*nativeCylinderPartial f domainS (s,t)+d*nativeCylinderPartial f domainT (s,t)) =
      nativePolarFirstMode f s t c d 1-
        (∫ r in (0:ℝ)..1,(1-r^2)*nativePolarFirstMode (nativeCylinderLaplacian f) s t c d r)/2 := by
  let A := nativePolarFirstMode f s t c d
  let G := nativePolarFirstModeRadialJet f s t c d
  let E := nativePolarFirstModeSecondRadialJet f s t c d
  let H := nativePolarFirstMode (nativeCylinderLaplacian f) s t c d
  let W := fun r : ℝ=>(1+r^2)*(A r/r)+(1-r^2)*G r
  have hA (r : ℝ) (hr : |r|<s) : HasDerivAt A (G r) r :=
    native_polar_firstMode_hasDerivAt f hf s t c d r hr
  have hG (r : ℝ) (hr : |r|<s) : HasDerivAt G (E r) r :=
    native_polar_firstModeRadialJet_hasDerivAt f hf s t c d r hr
  have hR (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : |r|<s := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt hs
  have hW (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : HasDerivAt W ((1-r^2)*H r) r := by
    have hrad := hR r (Ioo_subset_Icc_self hr)
    have hp := native_square_hasDerivAt r
    have hdA : HasDerivAt (fun y : ℝ=>A y/y) ((G r*r-A r)/r^2) r := by
      have hh : HasDerivAt (fun y : ℝ=>A y/y) ((G r*r-A r*1)/r^2) r :=
        (hA r hrad).div (hasDerivAt_id r) hr.1.ne'
      rwa [mul_one] at hh
    have hh := (((hasDerivAt_const r (1:ℝ)).add hp).mul hdA).add
      (((hasDerivAt_const r (1:ℝ)).sub hp).mul (hG r hrad))
    have hD : HasDerivAt W
        ((0+2*r)*(A r/r)+(1+r^2)*((G r*r-A r)/r^2)+
          ((0-2*r)*G r+(1-r^2)*E r)) r := hh
    have hEq : r^2*E r+r*G r-A r=r^2*H r := native_polar_firstMode_poisson f hf s t c d r hrad
    have hAlgebra : (0+2*r)*(A r/r)+(1+r^2)*((G r*r-A r)/r^2)+
        ((0-2*r)*G r+(1-r^2)*E r) = (1-r^2)*H r := by
      calc
        _=((1-r^2)/r^2)*(r^2*E r+r*G r-A r):=by field_simp [hr.1.ne']; ring
        _=_:=by rw [hEq]; field_simp [hr.1.ne']
    exact hAlgebra ▸ hD
  have hR0 : |(0:ℝ)|<s := hR 0 ⟨le_rfl,zero_le_one⟩
  have hR1 : |(1:ℝ)|<s := hR 1 ⟨zero_le_one,le_rfl⟩
  have hA0 : A 0=0 := native_first_mode_zero_radius f s t c d
  have hAr : Tendsto (fun r : ℝ=>A r/r) (𝓝[>]0) (𝓝 (G 0)) := by
    have h := (hA 0 hR0).tendsto_slope_zero_right
    apply h.congr
    intro r
    rw [zero_add,hA0,sub_zero,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hG0 : Tendsto G (𝓝[>]0) (𝓝 (G 0)) :=
    (hG 0 hR0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hSq : Tendsto (fun r : ℝ=>r^2) (𝓝[>]0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ=>r^2) := continuous_id.pow 2
    simpa only [zero_pow (by decide : 2≠0)] using (h.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have hW0 : Tendsto W (𝓝[>]0) (𝓝 (2*G 0)) := by
    have hOne : Tendsto (fun _ : ℝ=>(1:ℝ)) (𝓝[>]0) (𝓝 1) := tendsto_const_nhds
    have hh := ((hOne.add hSq).mul hAr).add ((hOne.sub hSq).mul hG0)
    change Tendsto W (𝓝[>]0) (𝓝 ((1+0)*G 0+(1-0)*G 0)) at hh
    simpa only [add_zero,sub_zero,one_mul,←two_mul] using hh
  have hWC : ContinuousAt W 1 :=
    ((continuousAt_const.add (continuous_id.pow 2).continuousAt).mul
      ((hA 1 hR1).continuousAt.div continuousAt_id one_ne_zero)).add
      ((continuousAt_const.sub (continuous_id.pow 2).continuousAt).mul (hG 1 hR1).continuousAt)
  have hW1 : Tendsto W (𝓝[<]1) (𝓝 (2*A 1)) := by
    have h := hWC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
    simpa only [W,one_pow,show (1:ℝ)+1=2 by norm_num,div_one,sub_self,zero_mul,add_zero] using h
  have hHC : ContinuousOn H (Icc (0:ℝ) 1) :=
    (native_polar_firstMode_continuousOn _ (native_cylinder_laplacian_smoothOn f hf) s t c d).mono
      (fun r hr=>abs_lt.mp (hR r hr))
  have hI : IntervalIntegrable (fun r : ℝ=>(1-r^2)*H r) volume 0 1 :=
    ((continuousOn_const.sub (continuous_id.pow 2).continuousOn).mul hHC).intervalIntegrable_of_Icc zero_le_one
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hW hI hW0 hW1
  have hNord : G 0=π*(c*nativeCylinderPartial f domainS (s,t)+d*nativeCylinderPartial f domainT (s,t)) :=
    native_first_mode_radial_zero_radius f s t c d
  change _ = A 1-(∫ r in (0:ℝ)..1,(1-r^2)*H r)/2
  rw [←hNord,hh]
  ring

#print axioms native_disk_log_green_radial_derivative
#print axioms native_disk_log_green_gradient_formula
end CannasHarness.Smooth.Ch11HoferEnergy

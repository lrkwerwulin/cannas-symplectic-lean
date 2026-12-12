import CannasHarness.Chapter11HoferNativeDiskSquareComparison
import CannasHarness.Chapter11HoferNativeAffineUpperBarrier

/-! An unscaled contraction of the true angular excess over the
instantaneous mean. The positive-superharmonic test is constructed
from the sharp upper action barrier, not assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

theorem native_periodic_integral_centered_unit_eq
    (f : ℝ→ℝ) (hf : Continuous f) (hPer : Function.Periodic f 1) (t : ℝ) :
    (∫ y in (-1/2:ℝ)..(1/2:ℝ),f (t+y))=∫ y in (0:ℝ)..1,f y := by
  let I := fun x : ℝ=>∫ y in (0:ℝ)..x,f y
  let G := fun x : ℝ=>I (x+1)-I x
  have hI (x : ℝ) : HasDerivAt I (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (μ:=volume) _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG (x : ℝ) : HasDerivAt G 0 x := by
    have hZ : HasDerivAt (fun y : ℝ=>y+1) 1 x := (hasDerivAt_id x).add_const 1
    have hX : HasDerivAt (fun y : ℝ=>I (y+1)) (f (x+1)*1) x := by
      have hc := HasDerivAt.comp (h:=fun y : ℝ=>y+1) (h₂:=I) x (hI (x+1)) hZ
      exact hc
    have hP : f (x+1)=f x := hPer x
    have h := hX.sub (hI x)
    rw [mul_one,hP,sub_self] at h
    exact h
  have hMon := monotone_of_hasDerivAt_nonneg hG (fun _=>le_rfl)
  have hAnt := antitone_of_hasDerivAt_nonpos hG (fun _=>le_rfl)
  have hConst (x : ℝ) : G x=G 0 := by
    rcases le_total x 0 with h | h
    · exact le_antisymm (hMon h) (hAnt h)
    · exact le_antisymm (hAnt h) (hMon h)
  have hJ (x : ℝ) : (∫ y in x..(x+1),f y)=G x := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ:=volume) (0:ℝ) x) (hf.intervalIntegrable x (x+1))
    change I x+(∫ y in x..(x+1),f y)=I (x+1) at h
    exact eq_sub_of_add_eq' h
  calc
    _=(∫ y in (t-1/2)..(t-1/2+1),f y) := by
      rw [intervalIntegral.integral_comp_add_left]
      congr 1 <;> ring
    _=G (t-1/2):=hJ _
    _=G 0:=hConst _
    _=_:=by simpa only [zero_add] using (hJ 0).symm

private theorem native_halfPlane_complement_affine_laplacian
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (L K : ℝ) (z : P)
    (hz : z∈hoferOpenHalfPlane) :
    nativeCylinderLaplacian (fun p : P=>K+L*p.1-f p) z = -nativeCylinderLaplacian f z := by
  have h : nativeCylinderLaplacian (-f) z = -nativeCylinderLaplacian f z := by
    have hN (u : P→ℝ) (v : P) :
        nativeCylinderPartial (-u) v= -nativeCylinderPartial u v := by
      funext p
      simp only [nativeCylinderPartial,Pi.neg_apply,fderiv_neg,neg_apply]
    simp only [nativeCylinderLaplacian,hN,Pi.neg_apply,neg_add]
  have hC : ContDiffOn ℝ ∞ (-f) hoferOpenHalfPlane := hf.neg
  obtain ⟨s,t⟩ := z
  have hh := native_halfPlane_affine_sub_plus_quadratic_laplacian (-f) hC (-L) (-K) 0 0 0 s t hz.1
  simp only [zero_mul,mul_zero,add_zero] at hh
  have he : (fun p : P=> -f p-(-L*p.1+ -K)) = (fun p : P=>K+L*p.1-f p) := by
    funext p
    ring
  exact (he ▸ hh).trans h

def nativeHalfAngularExcess (f : P→ℝ) (s : ℝ) : ℝ :=
  nativeHalfAngularMaximum f s-nativeHalfLongitudinalMean f s

theorem native_half_angular_excess_nonnegative (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (s : ℝ) (hs : 0<s) : 0≤nativeHalfAngularExcess f s :=
  sub_nonneg.mpr (native_half_longitudinal_mean_le_angular_max f hf s hs)

/-- One-step genuine unscaled contraction with the exact loss of
the renormalized mean. Diffusion across a fixed disk controls the
positive angular excess; no pointwise control of negative dips. -/
theorem native_periodic_subharmonic_angular_excess_contract
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (hLap : ∀ z∈hoferOpenHalfPlane,0≤nativeCylinderLaplacian f z)
    (L : ℝ)
    (hBar : ∀ r>0,∀ s≥r,∀ t : ℝ,f (s,t)≤nativeHalfAngularMaximum f r+L*(s-r))
    (hMean : AntitoneOn (fun r : ℝ=>nativeHalfLongitudinalMean f r-L*r) (Ioi (0:ℝ)))
    (s : ℝ) (hs : 1<s) :
    nativeHalfAngularExcess f s≤(1-π⁻¹)*nativeHalfAngularExcess f (s-1)+
      ((nativeHalfLongitudinalMean f (s-1)-L*(s-1))-(nativeHalfLongitudinalMean f s-L*s)) := by
  let r := s-1
  let B := nativeHalfAngularMaximum f
  let m := nativeHalfLongitudinalMean f
  let K := B r-L*r
  let v := fun p : P=>K+L*p.1-f p
  let I := Icc (-1/2:ℝ) (1/2:ℝ)
  have hr : 0<r := by dsimp [r]; linarith
  have hs0 : 0<s := by linarith
  have hv : ContDiffOn ℝ ∞ v hoferOpenHalfPlane := by dsimp [v]; fun_prop
  have hVL : ∀ z∈hoferOpenHalfPlane,nativeCylinderLaplacian v z≤0 := by
    intro z hz
    rw [native_halfPlane_complement_affine_laplacian f hf L K z hz]
    exact neg_nonpos.mpr (hLap z hz)
  obtain ⟨t,_,hFt,_⟩ := native_half_angular_maximum_realized f hf s hs0
  have hVN (z : P) (hz : z∈nativeUnitCoordinateDisk) : 0≤v (s+z.1,t+z.2) := by
    have hz1 := (abs_le.mp (nativeUnitCoordinateDisk_abs_fst_le hz)).1
    have hF := hBar r hr (s+z.1) (by dsimp [r]; linarith) (t+z.2)
    change 0≤K+L*(s+z.1)-f (s+z.1,t+z.2)
    dsimp [K]
    linarith [mul_sub L (s+z.1) r]
  have hS := native_nonnegative_superharmonic_unit_square_le_center v hv hVL s t hs hVN
  have hSlice : ∀ x∈I,
      (∫ y in (-1/2:ℝ)..(1/2:ℝ),v (s+x,t+y))=K-(m (s+x)-L*(s+x)) := by
    intro x hx
    have hX : 0<s+x := by linarith [hx.1]
    have hVC : Continuous (fun y : ℝ=>v (s+x,y)) := hv.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hX,mem_univ _⟩)
    have hP : Function.Periodic (fun y : ℝ=>v (s+x,y)) 1 := fun y=>by
      have h := hPer (s+x) hX y
      change f (s+x,y+1)=f (s+x,y) at h
      change K+L*(s+x)-f (s+x,y+1)=K+L*(s+x)-f (s+x,y)
      rw [h]
    rw [native_periodic_integral_centered_unit_eq _ hVC hP]
    have hFC : Continuous (fun y : ℝ=>f (s+x,y)) := hf.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hX,mem_univ _⟩)
    change (∫ y in (0:ℝ)..1,K+L*(s+x)-f (s+x,y))=_
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c:=K+L*(s+x)))
      (hFC.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,one_smul]
    change K+L*(s+x)-m (s+x)=_
    ring
  have hI : IntervalIntegrable (fun x : ℝ=>∫ y in (-1/2:ℝ)..(1/2:ℝ),v (s+x,t+y))
      volume (-1/2) (1/2) := by
    have hM : ContinuousOn m (Ioi (0:ℝ)) :=
      fun y hy=>(actual_open_halfPlane_differentiate_longitudinal_mean f hf y hy).continuousAt.continuousWithinAt
    have hMC : ContinuousOn (fun x : ℝ=>m (s+x)) I := hM.comp
      ((continuous_const.add continuous_id).continuousOn)
      (fun x hx=>by change 0<s+x; linarith [hx.1])
    have hQ : ContinuousOn (fun x : ℝ=>K-(m (s+x)-L*(s+x))) I :=
      continuousOn_const.sub (hMC.sub (continuous_const.mul (continuous_const.add continuous_id)).continuousOn)
    exact (hQ.congr hSlice).intervalIntegrable_of_Icc (by norm_num)
  have hBound : ∀ x∈I,nativeHalfAngularExcess f r≤∫ y in (-1/2:ℝ)..(1/2:ℝ),v (s+x,t+y) := by
    intro x hx
    have hXR : r≤s+x := by dsimp [r]; linarith [hx.1]
    have hX : 0<s+x := hr.trans_le hXR
    rw [hSlice x hx]
    have hh := hMean (show r∈Ioi (0:ℝ) from hr) (show s+x∈Ioi (0:ℝ) from hX) hXR
    change m (s+x)-L*(s+x)≤m r-L*r at hh
    change B r-m r≤K-(m (s+x)-L*(s+x))
    dsimp [K]
    linarith
  have hLower := intervalIntegral.integral_mono_on (by norm_num : (-1/2:ℝ)≤1/2)
    (intervalIntegrable_const (c:=nativeHalfAngularExcess f r)) hI hBound
  rw [intervalIntegral.integral_const,show ((1/2:ℝ)-(-1/2))=1 by norm_num,one_smul] at hLower
  have hOrd := (div_le_iff₀ Real.pi_pos).mpr ((hLower.trans hS).trans_eq (mul_comm π (v (s,t))))
  change nativeHalfAngularExcess f r/π≤K+L*s-f (s,t) at hOrd
  rw [hFt] at hOrd
  change (B r-m r)/π≤K+L*s-B s at hOrd
  change B s-m s≤(1-π⁻¹)*(B r-m r)+((m r-L*r)-(m s-L*s))
  rw [div_eq_mul_inv] at hOrd
  dsimp [K] at hOrd
  nlinarith only [hOrd]

#print axioms native_periodic_integral_centered_unit_eq
#print axioms native_periodic_subharmonic_angular_excess_contract
end CannasHarness.Smooth.Ch11HoferEnergy

import CannasHarness.Chapter11HoferNativeCircularMeanComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The actual first polar mode of a real smooth function satisfies
its scalar Poisson ODE in the literal cylinder coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
noncomputable section
open scoped ContDiff Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativeFirstModeWeight (c d θ : ℝ) : ℝ := c*Real.cos θ+d*Real.sin θ
def nativeFirstModeWeightDerivative (c d θ : ℝ) : ℝ := c*(-Real.sin θ)+d*Real.cos θ

theorem native_firstModeWeight_hasDerivAt (c d θ : ℝ) :
    HasDerivAt (nativeFirstModeWeight c d) (nativeFirstModeWeightDerivative c d θ) θ :=
  ((Real.hasDerivAt_cos θ).const_mul c).add ((Real.hasDerivAt_sin θ).const_mul d)

theorem native_firstModeWeightDerivative_hasDerivAt (c d θ : ℝ) :
    HasDerivAt (nativeFirstModeWeightDerivative c d) (-nativeFirstModeWeight c d θ) θ := by
  have h := ((Real.hasDerivAt_sin θ).neg.const_mul c).add ((Real.hasDerivAt_cos θ).const_mul d)
  have he : c*(-Real.cos θ)+d*(-Real.sin θ)= -nativeFirstModeWeight c d θ := by
    unfold nativeFirstModeWeight
    ring
  exact he ▸ h

theorem native_firstModeWeight_continuous (c d : ℝ) : Continuous (nativeFirstModeWeight c d) :=
  continuous_iff_continuousAt.mpr (fun θ=>(native_firstModeWeight_hasDerivAt c d θ).continuousAt)

theorem native_firstModeWeightDerivative_continuous (c d : ℝ) :
    Continuous (nativeFirstModeWeightDerivative c d) :=
  continuous_iff_continuousAt.mpr (fun θ=>(native_firstModeWeightDerivative_hasDerivAt c d θ).continuousAt)

def nativePolarFirstMode (f : P→ℝ) (s t c d r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, nativeFirstModeWeight c d θ*f (nativePolarPoint s t r θ)

def nativePolarFirstModeRadialJet (f : P→ℝ) (s t c d r : ℝ) : ℝ :=
  ∫ θ in (-π)..π,nativeFirstModeWeight c d θ*nativePolarRadialJet f s t r θ

def nativePolarFirstModeSecondRadialJet (f : P→ℝ) (s t c d r : ℝ) : ℝ :=
  ∫ θ in (-π)..π,nativeFirstModeWeight c d θ*nativePolarSecondRadialJet f s t r θ

theorem native_cylinder_laplacian_smoothOn (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) :
    ContDiffOn ℝ ∞ (nativeCylinderLaplacian f) hoferOpenHalfPlane :=
  (nativeCylinderPartial_smoothOn_halfPlane _ (nativeCylinderPartial_smoothOn_halfPlane f hf domainS) domainS).add
    (nativeCylinderPartial_smoothOn_halfPlane _ (nativeCylinderPartial_smoothOn_halfPlane f hf domainT) domainT)

theorem native_polar_firstMode_hasDerivAt (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d r : ℝ) (hr : |r|<s) :
    HasDerivAt (nativePolarFirstMode f s t c d) (nativePolarFirstModeRadialJet f s t c d r) r := by
  have hW : Continuous (fun z : P=>nativeFirstModeWeight c d z.2) :=
    (native_firstModeWeight_continuous c d).comp continuous_snd
  exact native_open_compact_interval_integral_hasDerivAt (Ioo (-s) s) isOpen_Ioo _ _
    (hW.continuousOn.mul (native_polar_continuousOn_apply f hf.continuousOn s t))
    (hW.continuousOn.mul (native_polar_continuousOn_radialJet f hf s t))
    (fun q hq θ=>(native_polar_radial_hasDerivAt f hf s t q θ (abs_lt.mpr hq)).const_mul
      (nativeFirstModeWeight c d θ)) _ _ _ (by linarith [Real.pi_pos]) (abs_lt.mp hr)

theorem native_polar_firstModeRadialJet_hasDerivAt (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d r : ℝ) (hr : |r|<s) :
    HasDerivAt (nativePolarFirstModeRadialJet f s t c d) (nativePolarFirstModeSecondRadialJet f s t c d r) r := by
  have hW : Continuous (fun z : P=>nativeFirstModeWeight c d z.2) :=
    (native_firstModeWeight_continuous c d).comp continuous_snd
  exact native_open_compact_interval_integral_hasDerivAt (Ioo (-s) s) isOpen_Ioo _ _
    (hW.continuousOn.mul (native_polar_continuousOn_radialJet f hf s t))
    (hW.continuousOn.mul (native_polar_continuousOn_second_and_angularDerivative f hf s t).1)
    (fun q hq θ=>(native_polar_radialJet_hasDerivAt f hf s t q θ (abs_lt.mpr hq)).const_mul
      (nativeFirstModeWeight c d θ)) _ _ _ (by linarith [Real.pi_pos]) (abs_lt.mp hr)

theorem native_polar_firstMode_continuousOn (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d : ℝ) :
    ContinuousOn (nativePolarFirstMode f s t c d) (Ioo (-s) s) :=
  fun r hr=>(native_polar_firstMode_hasDerivAt f hf s t c d r (abs_lt.mpr hr)).continuousAt.continuousWithinAt

/-- Weighted angular integration by parts with true closed angular
coordinates yields the exact first-mode radial Poisson equation. -/
theorem native_polar_firstMode_poisson (f : P→ℝ)
    (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s t c d r : ℝ) (hr : |r|<s) :
    r^2*nativePolarFirstModeSecondRadialJet f s t c d r+
      r*nativePolarFirstModeRadialJet f s t c d r-nativePolarFirstMode f s t c d r =
      r^2*nativePolarFirstMode (nativeCylinderLaplacian f) s t c d r := by
  let p := nativeFirstModeWeight c d
  let p' := nativeFirstModeWeightDerivative c d
  let g := fun θ : ℝ=>f (nativePolarPoint s t r θ)
  let T := nativePolarScaledAngularJet f s t r
  let T' := nativePolarAngularJetDerivative f s t r
  let R1 := nativePolarRadialJet f s t r
  let R2 := nativePolarSecondRadialJet f s t r
  have hπ : -π≤π := by linarith [Real.pi_pos]
  have hPD (θ : ℝ) : HasDerivAt p (p' θ) θ := native_firstModeWeight_hasDerivAt c d θ
  have hP'D (θ : ℝ) : HasDerivAt p' (-p θ) θ := native_firstModeWeightDerivative_hasDerivAt c d θ
  have hGD (θ : ℝ) : HasDerivAt g (r*T θ) θ := native_polar_angular_hasDerivAt f hf s t r θ hr
  have hTD (θ : ℝ) : HasDerivAt T (T' θ) θ := native_polar_scaledAngularJet_hasDerivAt f hf s t r θ hr
  have hPC : Continuous p := native_firstModeWeight_continuous c d
  have hP'C : Continuous p' := native_firstModeWeightDerivative_continuous c d
  have hGC : Continuous g := continuous_iff_continuousAt.mpr (fun θ=>(hGD θ).continuousAt)
  have hTC : Continuous T := continuous_iff_continuousAt.mpr (fun θ=>(hTD θ).continuousAt)
  have hT'C : Continuous T' :=
    (native_polar_continuousOn_second_and_angularDerivative f hf s t).2.comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ=>⟨abs_lt.mp hr,mem_univ θ⟩)
  have hR1C : Continuous R1 :=
    (native_polar_continuousOn_radialJet f hf s t).comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ=>⟨abs_lt.mp hr,mem_univ θ⟩)
  have hR2C : Continuous R2 :=
    (native_polar_continuousOn_second_and_angularDerivative f hf s t).1.comp_continuous
      (continuous_const.prodMk continuous_id) (fun θ=>⟨abs_lt.mp hr,mem_univ θ⟩)
  have hPt : p π=p (-π) := by simp [p,nativeFirstModeWeight,Real.cos_neg,Real.sin_neg]
  have hP't : p' π=p' (-π) := by simp [p',nativeFirstModeWeightDerivative,Real.cos_neg,Real.sin_neg]
  have hGt : g π=g (-π) := by simp [g,nativePolarPoint,Real.cos_neg,Real.sin_neg]
  have hTt : T π=T (-π) := native_polar_scaledAngularJet_closed f s t r
  have hPT : IntervalIntegrable (fun θ : ℝ=>p θ*T' θ) volume (-π) π :=
    (hPC.mul hT'C).intervalIntegrable _ _
  have hP'T : IntervalIntegrable (fun θ : ℝ=>p' θ*T θ) volume (-π) π :=
    (hP'C.mul hTC).intervalIntegrable _ _
  have hPg : IntervalIntegrable (fun θ : ℝ=>p θ*g θ) volume (-π) π :=
    (hPC.mul hGC).intervalIntegrable _ _
  have hB1 : (∫ θ in (-π)..π,p' θ*T θ)+(∫ θ in (-π)..π,p θ*T' θ)=0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _=>(hPD θ).mul (hTD θ)) (hP'T.add hPT)
    change (∫ θ in (-π)..π,p' θ*T θ+p θ*T' θ)=p π*T π-p (-π)*T (-π) at h
    rwa [intervalIntegral.integral_add hP'T hPT,hPt,hTt,sub_self] at h
  have hB2 : r*(∫ θ in (-π)..π,p' θ*T θ)=∫ θ in (-π)..π,p θ*g θ := by
    have hD (θ : ℝ) : HasDerivAt (fun θ : ℝ=>p' θ*g θ) (-(p θ*g θ)+r*(p' θ*T θ)) θ := by
      have h := (hP'D θ).mul (hGD θ)
      have he : (-p θ)*g θ+p' θ*(r*T θ)=-(p θ*g θ)+r*(p' θ*T θ) := by ring
      exact he ▸ h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _=>hD θ) (hPg.neg.add (hP'T.const_mul r))
    have hNeg : IntervalIntegrable (fun θ : ℝ=>-(p θ*g θ)) volume (-π) π := hPg.neg
    rw [intervalIntegral.integral_add hNeg (hP'T.const_mul r),intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul] at h
    change _=p' π*g π-p' (-π)*g (-π) at h
    rw [hP't,hGt,sub_self] at h
    linarith
  have hR1 : IntervalIntegrable (fun θ : ℝ=>p θ*R1 θ) volume (-π) π := (hPC.mul hR1C).intervalIntegrable _ _
  have hR2 : IntervalIntegrable (fun θ : ℝ=>p θ*R2 θ) volume (-π) π := (hPC.mul hR2C).intervalIntegrable _ _
  have hEq :
      r*(∫ θ in (-π)..π,p θ*R2 θ)+(∫ θ in (-π)..π,p θ*R1 θ)+(∫ θ in (-π)..π,p θ*T' θ) =
      r*nativePolarFirstMode (nativeCylinderLaplacian f) s t c d r := by
    have h := intervalIntegral.integral_congr (μ:=volume) (a:=-π) (b:=π) (fun θ _=>show
      r*(p θ*R2 θ)+p θ*R1 θ+p θ*T' θ =
      r*(p θ*nativeCylinderLaplacian f (nativePolarPoint s t r θ)) by
        linear_combination p θ * (native_polar_exact_weighted_laplacian f s t r θ))
    rwa [intervalIntegral.integral_add ((hR2.const_mul r).add hR1) hPT,
      intervalIntegral.integral_add (hR2.const_mul r) hR1,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
  change r^2*(∫ θ in (-π)..π,p θ*R2 θ)+r*(∫ θ in (-π)..π,p θ*R1 θ)-(∫ θ in (-π)..π,p θ*g θ)=_
  linear_combination r*hEq-r*hB1+hB2

#print axioms native_polar_firstMode_hasDerivAt
#print axioms native_polar_firstModeRadialJet_hasDerivAt
#print axioms native_polar_firstMode_poisson
end CannasHarness.Smooth.Ch11HoferEnergy

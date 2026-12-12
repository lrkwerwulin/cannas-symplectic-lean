import CannasHarness.Chapter11HoferNativeLongitudinalMeanCurvature

/-! Exact finite-energy mean drift and its asymptotic slope, with
actual horizontal tail mass rather than a supplied error model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

private theorem actual_slope_atTop_of_secant_squeeze (m A : ℝ→ℝ) (L : ℝ)
    (hA : Tendsto A atTop (𝓝 L))
    (hSec : ∀ r>0,∀ s≥r,A r*(s-r)≤m s-m r ∧ m s-m r≤L*(s-r)) :
    Tendsto (fun s : ℝ=>m s/s) atTop (𝓝 L) := by
  have hShift (q C : ℝ) : Tendsto (fun s : ℝ=>q+C/s) atTop (𝓝 q) := by
    have hid : Tendsto (fun s : ℝ=>s) atTop atTop := tendsto_id
    simpa only [add_zero] using (tendsto_const_nhds (x:=q)).add (hid.const_div_atTop C)
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨q,hbq,hq⟩ := exists_between hb
    obtain ⟨r,hr,hAr⟩ := ((eventually_gt_atTop (0:ℝ)).and ((tendsto_order.1 hA).1 q hq)).exists
    have hshift := (tendsto_order.1 (hShift q (m r-q*r))).1 b hbq
    filter_upwards [eventually_ge_atTop r,hshift] with s hs hclose
    have hs0 : 0<s := hr.trans_le hs
    have hLo : q+(m r-q*r)/s≤m s/s := by
      apply (le_div_iff₀ hs0).mpr
      rw [add_mul,div_mul_cancel₀ _ hs0.ne']
      have hmul := mul_le_mul_of_nonneg_right hAr.le (sub_nonneg.mpr hs)
      linarith [(hSec r hr s hs).1]
    exact hclose.trans_le hLo
  · intro b hb
    have hshift := (tendsto_order.1 (hShift L (m 1-L*1))).2 b hb
    filter_upwards [eventually_ge_atTop (1:ℝ),hshift] with s hs hclose
    have hs0 : 0<s := zero_lt_one.trans_le hs
    have hHi : m s/s≤L+(m 1-L*1)/s := by
      apply (div_le_iff₀ hs0).mpr
      rw [add_mul,div_mul_cancel₀ _ hs0.ne']
      linarith [(hSec 1 zero_lt_one s hs).2]
    exact hHi.trans_lt hclose

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Signed linear drift of the literal real-coordinate mean.
For 0<r≤s the loss of m(s)-Ls is exactly the integral of future
horizontal area, and lies between zero and the initial tail times
s-r. The normalized mean tends to L without a first-moment premise.
No bounded remainder, angular oscillation control, or jet estimate
is inferred from finite Hofer energy alone. -/
theorem actual_finite_hofer_mean_drift_and_tail_loss
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞)) :
    ∃ L : ℝ, Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>nativeHalfLongitudinalMean F.a s/s) atTop (𝓝 L) ∧
      AntitoneOn (fun s : ℝ=>nativeHalfLongitudinalMean F.a s-L*s) (Ioi (0:ℝ)) ∧
      ∀ r>0,∀ s≥r,
        let loss := (nativeHalfLongitudinalMean F.a r-L*r)-(nativeHalfLongitudinalMean F.a s-L*s)
        let tail := fun (q : ℝ)=>(∫⁻ z in halfStripTail q, ENNReal.ofReal
          (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)).toReal
        loss=(∫ q in r..s, tail q) ∧ 0≤loss ∧ loss≤(s-r)*tail r := by
  let m := nativeHalfLongitudinalMean F.a
  let A := nativeHalfSliceAction α F.u
  let tail := fun (q : ℝ)=>(∫⁻ z in halfStripTail q, ENNReal.ofReal
    (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)).toReal
  obtain ⟨L,hA,hMass,hMon,hBound⟩ :=
    actual_finite_hofer_halfStrip_action_limit α hα R hR J F hJ hSeam hE
  have hSec (r : ℝ) (hr : 0<r) (s : ℝ) (hrs : r≤s) :
      A r*(s-r)≤m s-m r ∧ m s-m r≤L*(s-r) := by
    obtain ⟨hI,hG⟩ := actual_hofer_halfStrip_longitudinal_gain_and_action_integrable α R J F r s hr hrs
    have h₁ := intervalIntegral.integral_mono_on hrs (intervalIntegrable_const (c:=A r)) hI
      (fun q hq=>hMon hr (hr.trans_le hq.1) hq.1)
    have h₂ := intervalIntegral.integral_mono_on hrs hI (intervalIntegrable_const (c:=L))
      (fun q hq=>hBound q (hr.trans_le hq.1))
    rw [←hG,intervalIntegral.integral_const,smul_eq_mul,mul_comm] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have hSlope : Tendsto (fun s : ℝ=>m s/s) atTop (𝓝 L) :=
    actual_slope_atTop_of_secant_squeeze m A L hA hSec
  have hLoss (r : ℝ) (hr : 0<r) (s : ℝ) (hrs : r≤s) :
      0≤(m r-L*r)-(m s-L*s) := by
    linarith [(hSec r hr s hrs).2]
  refine ⟨L,hA,hSlope,fun r hr s _ hrs=>sub_nonneg.mp (hLoss r hr s hrs),?_⟩
  intro r hr s hrs
  change (m r-L*r)-(m s-L*s)=(∫ q in r..s,tail q) ∧
    0≤(m r-L*r)-(m s-L*s) ∧ (m r-L*r)-(m s-L*s)≤(s-r)*tail r
  obtain ⟨hI,hG⟩ := actual_hofer_halfStrip_longitudinal_gain_and_action_integrable α R J F r s hr hrs
  have hd (q : ℝ) (hq : 0<q) : tail q=L-A q := by
    have hu := hMass q hq
    change L=A q+tail q at hu
    linarith
  refine ⟨?_,hLoss r hr s hrs,?_⟩
  · have h := intervalIntegral.integral_congr (μ:=volume) (fun q hq=>hd q (by
      rw [uIcc_of_le hrs] at hq
      exact hr.trans_le hq.1))
    rw [intervalIntegral.integral_sub (intervalIntegrable_const (c:=L)) hI,
      intervalIntegral.integral_const,smul_eq_mul,←hG] at h
    rw [h]
    ring
  · calc
      _≤L*(s-r)-A r*(s-r) := by linarith [(hSec r hr s hrs).1]
      _=(s-r)*(L-A r) := by ring
      _=(s-r)*tail r := by rw [hd r hr]

/-- In the true upward-escaping case the asymptotic slope of the
actual mean is strictly positive and agrees with the action limit. -/
theorem actual_finite_hofer_escaping_end_mean_positive_linear_slope
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ, ∃ s>1,C<nativeHalfLongitudinalMean F.a s) :
    ∃ L : ℝ, 0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>nativeHalfLongitudinalMean F.a s/s) atTop (𝓝 L) := by
  obtain ⟨L,hA,hSlope,_,_⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  obtain ⟨L',hPos,hA',_⟩ := actual_finite_hofer_halfStrip_positive_mean_end_has_positive_action
    α hα R hR J F hJ hSeam hE hEscape
  have he := tendsto_nhds_unique hA hA'
  exact ⟨L,he.symm ▸ hPos,hA,hSlope⟩

#print axioms actual_finite_hofer_mean_drift_and_tail_loss
#print axioms actual_finite_hofer_escaping_end_mean_positive_linear_slope
end CannasHarness.Smooth.Ch11HoferEnergy

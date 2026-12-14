import CannasHarness.Chapter11HoferNativeExteriorKernelNormalizedCircle
import CannasHarness.Chapter11HoferNativeExteriorKernelRadialApproach

/-! The normalized smooth exterior kernels concentrate at the
same actual boundary point. The proof uses only their verified
unit mass, positivity, uniform far decay, and continuity of the
tested boundary function at the actual point. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 27000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm

theorem native_hofer_exterior_kernel_boundary_limit
    {r : ℝ} (hr : 0<r) {p : P} (hp : p∈nativeRoundBoundary r)
    (g : P→ℝ) (hg : ContinuousAt g p) (hgc : Continuous (fun t=>g (nativeHoferCircle r t))) :
    Tendsto (fun n=>∫ t in (0:ℝ)..1,
      nativeHoferExteriorDiskTest (nativeHoferExteriorRadialPole p n) (nativeHoferCircle r t)*
        g (nativeHoferCircle r t)) atTop (𝓝 (g p)) := by
  let w := fun n t=>nativeHoferExteriorDiskTest (nativeHoferExteriorRadialPole p n) (nativeHoferCircle r t)
  let h := fun t=>g (nativeHoferCircle r t)
  let δg := fun t=>h t-g p
  let error := fun n t=>w n t*δg t
  have hE := native_hofer_exterior_radial_pole_is_strictly_outside hr hp
  have hW (n : ℕ) : Continuous (w n) := native_hofer_exterior_kernel_on_circle_continuous hr (hE n)
  have hMass (n : ℕ) : (∫ t in (0:ℝ)..1,w n t)=1 :=
    native_hofer_exterior_disk_kernel_one_turn_mass hr (hE n)
  have hW0 (n : ℕ) (t : ℝ) : 0≤w n t :=
    (native_hofer_exterior_disk_test_positive_on_closed_disk hr (hE n)
      (native_hofer_circle_in_closed_disk r t)).le
  have hCont : Continuous δg := hgc.sub continuous_const
  obtain ⟨u,hu,hM⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMaxOn
    ⟨0,by simp⟩ hCont.abs.continuousOn
  let B := |δg u|
  have hB0 : 0≤B := abs_nonneg _
  have hB (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |δg t|≤B := hM ht
  have hError (n : ℕ) : Continuous (error n) := (hW n).mul hCont
  have hSub (n : ℕ) : (∫ t in (0:ℝ)..1,error n t)=(∫ t in (0:ℝ)..1,w n t*h t)-g p := by
    have he : (error n)=fun t=>w n t*h t-(g p)*w n t := by
      funext t
      dsimp [error,δg]
      ring
    have h1 : IntervalIntegrable (fun t=>w n t*h t) volume 0 1 :=
      ((hW n).mul (show Continuous h from hgc)).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun t=>(g p)*w n t) volume 0 1 :=
      ((continuous_const (y:=g p)).mul (hW n)).intervalIntegrable 0 1
    rw [he]
    change (∫ t in (0:ℝ)..1,w n t*h t-(g p)*w n t)=_
    rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,hMass,mul_one]
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hq : 0<ε/4 := by positivity
  let η := (ε/4)/(1+B)
  have hη : 0<η := div_pos hq (by linarith only [hB0])
  have hgC : ContinuousAt (fun z : ℂ=>g (Complex.equivRealProdCLM z)) (cx p) :=
    hg.comp (by simpa only [Complex.equivRealProdCLM.apply_symm_apply] using
      (Complex.equivRealProdCLM.continuous.continuousAt
       (x:=cx p)))
  obtain ⟨δ,hδ,hNear⟩ := (Metric.tendsto_nhds_nhds.1 hgC) (ε/4) hq
  have hc (y : P) (hy : ‖cx y-cx p‖<δ) : |g y-g p|<ε/4 := by
    have h := hNear (x:=cx y) (by simpa only [dist_eq_norm] using hy)
    simpa only [Real.dist_eq,Complex.equivRealProdCLM.apply_symm_apply] using h
  filter_upwards [native_hofer_exterior_disk_test_radial_uniform_off_actual_boundary_point hr hp hδ hη]
    with n hFar
  have hOff : ∀ t∈Icc (0:ℝ) 1,|error n t|≤(ε/4)*w n t+ε/4 := by
    intro t ht
    let y := nativeHoferCircle r t
    have hy : y∈nativeRoundBoundary r := native_hofer_circle_radius_sq r t
    change |w n t*(g y-g p)|≤_
    rw [abs_mul,abs_of_nonneg (hW0 n t)]
    rcases lt_or_ge ‖cx y-cx p‖ δ with hY|hY
    · calc
        _≤w n t*(ε/4) := mul_le_mul_of_nonneg_left (hc y hY).le (hW0 n t)
        _≤(ε/4)*w n t+ε/4 := by rw [mul_comm (w n t)]; exact le_add_of_nonneg_right hq.le
    · have hw : w n t≤η := hFar y hy hY
      calc
        _≤w n t*B := mul_le_mul_of_nonneg_left (hB t ht) (hW0 n t)
        _≤η*B := mul_le_mul_of_nonneg_right hw hB0
        _≤η*(1+B) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hη.le
        _=ε/4 := div_mul_cancel₀ _ (by linarith only [hB0])
        _≤_ := le_add_of_nonneg_left (mul_nonneg hq.le (hW0 n t))
  have hLinear : Continuous (fun t=>(ε/4)*w n t) := (continuous_const (y:=ε/4)).mul (hW n)
  have hV : Continuous (fun t=>(ε/4)*w n t+ε/4) := hLinear.add (continuous_const (y:=ε/4))
  have hEA : IntervalIntegrable (fun t=>|error n t|) volume 0 1 :=
    (hError n).abs.intervalIntegrable 0 1
  have hInt := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    hEA (hV.intervalIntegrable 0 1) hOff
  have hSum : (∫ t in (0:ℝ)..1,((ε/4)*w n t+ε/4))=ε/2 := by
    rw [intervalIntegral.integral_add (hLinear.intervalIntegrable 0 1)
      intervalIntegrable_const,intervalIntegral.integral_const_mul,hMass,mul_one,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul]
    ring
  have hSmall := (intervalIntegral.abs_integral_le_integral_abs
    (f:=error n) (by norm_num : (0:ℝ)≤1)).trans hInt
  rw [hSub,hSum] at hSmall
  change dist (∫ t in (0:ℝ)..1,w n t*h t) (g p)<ε
  rw [Real.dist_eq]
  exact hSmall.trans_lt (by linarith only [hε])

#print axioms native_hofer_exterior_kernel_boundary_limit
end CannasHarness.Smooth.Ch11HoferNativeBoundary

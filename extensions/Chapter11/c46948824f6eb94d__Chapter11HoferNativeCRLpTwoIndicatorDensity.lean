import CannasHarness.Chapter11HoferNativeCRLpTwoKernelContraction
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Extend the actual compact-indicator strong convergence by
inner regularity and the exact stock simple-function L² induction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
set_option synthInstance.maxHeartbeats 900000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_concentrating_Lp_kernel_error_distance
    (U : NativeHoferCRMollifierSequence) (n : ℕ) (q : P→W) (hq : MemLp q 2 ν) :
    dist (nativeHoferCRConcentratingLpOperator U n (hq.toLp q)) (hq.toLp q)=
      Real.sqrt (∫ x,‖nativeHoferCRWholeKernel q (U.kernel n) x-q x‖^2 ∂ν) := by
  rw [nativeHoferCRConcentratingLpOperator,native_hofer_CR_kernel_on_Lp_two_representative,
    dist_eq_norm,←MemLp.toLp_sub,native_hofer_CR_vector_Lp_two_norm_toLp]
  rfl

theorem native_hofer_CR_concentrating_Lp_kernel_compact_indicator_tends
    (U : NativeHoferCRMollifierSequence) (K : Set P) (hK : IsCompact K) (c : W) :
    let q := K.indicator (fun _=>c)
    let hq : MemLp q 2 ν := memLp_indicator_const 2 hK.measurableSet c (Or.inr hK.measure_ne_top)
    Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n (hq.toLp q)) atTop (𝓝 (hq.toLp q)) := by
  dsimp only
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp
    (native_hofer_CR_compact_vector_indicator_strong_squared_L2 U K hK c).2
  simp only [Function.comp_def,Real.sqrt_zero] at h
  apply h.congr
  intro n
  symm
  exact native_hofer_CR_concentrating_Lp_kernel_error_distance U n _ _

theorem native_hofer_CR_concentrating_Lp_kernel_convergence_isClosed
    (U : NativeHoferCRMollifierSequence) :
    IsClosed {q : NativeHoferCRWholeL2 |
      Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n q) atTop (𝓝 q)} := by
  apply isClosed_of_closure_subset
  intro q hq
  change Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n q) atTop (𝓝 q)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0<ε/3 := by linarith
  obtain ⟨g,hg,hqg⟩ := Metric.mem_closure_iff.mp hq (ε/3) hε'
  have hG : Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n g) atTop (𝓝 g) := hg
  filter_upwards [Metric.tendsto_nhds.mp hG (ε/3) hε'] with n hn
  let T := nativeHoferCRConcentratingLpOperator U n
  have hA : dist (T q) (T g)≤dist q g := native_hofer_CR_concentrating_Lp_kernel_dist_le U n q g
  have hD : dist (T q) q≤dist (T q) (T g)+dist (T g) g+dist g q := by
    linarith [dist_triangle (T q) (T g) g,dist_triangle (T q) g q]
  rw [dist_comm g q] at hD
  change dist (T q) q<ε
  change dist (T g) g<ε/3 at hn
  linarith

private theorem native_hofer_CR_nested_indicator_dist_sq
    {S K : Set P} (hS : MeasurableSet S) (hSF : ν S≠(⊤:ℝ≥0∞))
    (hK : IsCompact K) (hKS : K⊆S) (c : W) :
    let qS := S.indicator (fun _=>c)
    let qK := K.indicator (fun _=>c)
    let hqS : MemLp qS 2 ν := memLp_indicator_const 2 hS c (Or.inr hSF)
    let hqK : MemLp qK 2 ν := memLp_indicator_const 2 hK.measurableSet c (Or.inr hK.measure_ne_top)
    (dist (hqS.toLp qS) (hqK.toLp qK))^2=Measure.real ν (S \ K)*‖c‖^2 := by
  dsimp only
  rw [dist_eq_norm,←MemLp.toLp_sub,native_hofer_CR_vector_Lp_two_norm_toLp,
    Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]
  have hEq : (fun x : P=>‖(S.indicator (fun _=>c)-K.indicator (fun _=>c)) x‖^2)=
      (S \ K).indicator (fun _=>‖c‖^2) := by
    funext x
    by_cases hx : x∈K
    · simp [Pi.sub_apply,hx,hKS hx]
    · by_cases hy : x∈S <;> simp [Pi.sub_apply,hx,hy]
  rw [hEq,integral_indicator_const _ (hS.diff hK.measurableSet),smul_eq_mul]

theorem native_hofer_CR_concentrating_Lp_kernel_finite_indicator_tends
    (U : NativeHoferCRMollifierSequence) {S : Set P} (hS : MeasurableSet S)
    (hSF : ν S≠(⊤:ℝ≥0∞)) (c : W) :
    let q := S.indicator (fun _=>c)
    let hq : MemLp q 2 ν := memLp_indicator_const 2 hS c (Or.inr hSF)
    Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n (hq.toLp q)) atTop (𝓝 (hq.toLp q)) := by
  dsimp only
  let Good : Set NativeHoferCRWholeL2 :=
    {q | Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n q) atTop (𝓝 q)}
  apply (native_hofer_CR_concentrating_Lp_kernel_convergence_isClosed U).closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let δ := ε^2/(‖c‖^2+1)
  have hDen : 0<‖c‖^2+1 := by positivity
  have hδ : 0<δ := div_pos (by positivity) hDen
  obtain ⟨K,hKS,hK,hV⟩ := hS.exists_isCompact_sdiff_lt hSF (ENNReal.ofReal_ne_zero_iff.mpr hδ)
  let k := K.indicator (fun _=>c)
  let hk : MemLp k 2 ν := memLp_indicator_const 2 hK.measurableSet c (Or.inr hK.measure_ne_top)
  have hkG : hk.toLp k∈Good := native_hofer_CR_concentrating_Lp_kernel_compact_indicator_tends U K hK c
  refine ⟨hk.toLp k,hkG,?_⟩
  have hv : Measure.real ν (S \ K)<δ := by
    have hh := (ENNReal.toReal_lt_toReal hV.ne_top ENNReal.ofReal_ne_top).mpr hV
    simpa only [measureReal_def,ENNReal.toReal_ofReal hδ.le] using hh
  have hl : Measure.real ν (S \ K)*‖c‖^2<ε^2 := by
    have hp := (lt_div_iff₀ hDen).mp hv
    nlinarith [show 0≤Measure.real ν (S \ K) from ENNReal.toReal_nonneg]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [native_hofer_CR_nested_indicator_dist_sq hS hSF hK hKS c]
  exact hl

theorem native_hofer_CR_concentrating_Lp_kernel_tends
    (U : NativeHoferCRMollifierSequence) :
    ∀ q : NativeHoferCRWholeL2,Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n q) atTop (𝓝 q) := by
  letI : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
  apply Lp.induction (motive:=fun q : NativeHoferCRWholeL2=>
    Tendsto (fun n=>nativeHoferCRConcentratingLpOperator U n q) atTop (𝓝 q)) (by simp)
  · intro c S hS hSF
    exact native_hofer_CR_concentrating_Lp_kernel_finite_indicator_tends U hS hSF.ne c
  · intro f g hf hg _hDis hF hG
    have hEq : (fun n=>nativeHoferCRConcentratingLpOperator U n (hf.toLp f+hg.toLp g))=
        (fun n=>nativeHoferCRConcentratingLpOperator U n (hf.toLp f)+
          nativeHoferCRConcentratingLpOperator U n (hg.toLp g)) := by
      funext n
      exact native_hofer_CR_kernel_on_Lp_two_add (U.kernel n) _ _ _
    rw [hEq]
    exact hF.add hG
  · exact native_hofer_CR_concentrating_Lp_kernel_convergence_isClosed U

#print axioms native_hofer_CR_concentrating_Lp_kernel_compact_indicator_tends
#print axioms native_hofer_CR_concentrating_Lp_kernel_finite_indicator_tends
#print axioms native_hofer_CR_concentrating_Lp_kernel_tends
end CannasHarness.Smooth.Ch11HoferNativeBoundary

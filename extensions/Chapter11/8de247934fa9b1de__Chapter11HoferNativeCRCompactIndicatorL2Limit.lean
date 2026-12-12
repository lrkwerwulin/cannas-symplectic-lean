import CannasHarness.Chapter11HoferNativeCRIndicatorKernelMass

/-! The shell measure tends to zero for each true compact set.
The actual scalar and physical vector compact indicators converge in
the squared norm integral for a single authentic normalized sequence. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 780000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

/-- Actual concentrated smooth nonnegative kernels on the physical plane. -/
structure NativeHoferCRMollifierSequence where
  radius : ℕ→ℝ
  radius_pos : ∀ n,0<radius n
  radius_decay : Tendsto radius atTop (𝓝 0)
  kernel : ℕ→P→ℝ
  smooth : ∀ n,ContDiff ℝ ∞ (kernel n)
  nonneg : ∀ n x,0≤kernel n x
  support_bound : ∀ n,tsupport (kernel n)⊆ball (0:P) (radius n)
  unit_integral : ∀ n,(∫ x,kernel n x ∂ν)=1

theorem native_hofer_CR_exists_actual_concentrating_unit_kernels :
    Nonempty NativeHoferCRMollifierSequence := by
  obtain ⟨ρ,_hAnti,hPos,hT⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ)<1 by norm_num)
  have h (n : ℕ) : ∃ η : P→ℝ,ContDiff ℝ ∞ η ∧ (∀ x,0≤η x) ∧
      tsupport η⊆ball (0:P) (ρ n) ∧ (∫ x,η x ∂ν)=1 := by
    obtain ⟨η,hC,hNN,_hs,hTS,_hCo,_hNZ,_hI,h1,_hN⟩ :=
      native_hofer_CR_exists_smooth_nonnegative_mass_one_kernel (ρ n) (hPos n).1
    exact ⟨η,hC,hNN,hTS,h1⟩
  choose η hC hNN hS h1 using h
  exact ⟨⟨ρ,fun n=>(hPos n).1,hT,η,hC,hNN,hS,h1⟩⟩

theorem native_hofer_CR_compact_closed_shell_volume_tendsto_zero
    (K : Set P) (hK : IsCompact K) (ρ : ℕ→ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n=>Measure.real ν (cthickening (ρ n) K \ K)) atTop (𝓝 0) := by
  have hT : Tendsto (fun n=>Measure.real ν (cthickening (ρ n) K)) atTop (𝓝 (Measure.real ν K)) :=
    (ENNReal.tendsto_toReal hK.measure_ne_top).comp
      ((tendsto_measure_cthickening_of_isCompact (μ:=ν) hK).comp hρ)
  have hEq : (fun n=>Measure.real ν (cthickening (ρ n) K \ K))=
      (fun n=>Measure.real ν (cthickening (ρ n) K)-Measure.real ν K) := by
    funext n
    exact measureReal_sdiff (self_subset_cthickening K) hK.measurableSet
      hK.isBounded.cthickening.measure_lt_top.ne
  rw [hEq]
  have hD : Tendsto (fun n=>Measure.real ν (cthickening (ρ n) K)-Measure.real ν K) atTop
      (𝓝 (Measure.real ν K-Measure.real ν K)) := hT.sub tendsto_const_nhds
  simpa only [sub_self] using hD

theorem native_hofer_CR_compact_scalar_indicator_strong_squared_L2
    (U : NativeHoferCRMollifierSequence) (K : Set P) (hK : IsCompact K) :
    Tendsto (fun n=>∫ x,‖nativeHoferCRScalarIndicatorKernel K (U.kernel n) x -
      K.indicator (1:P→ℝ) x‖^2 ∂ν) atTop (𝓝 0) := by
  have hT := native_hofer_CR_compact_closed_shell_volume_tendsto_zero K hK U.radius U.radius_decay
  have hU : Tendsto (fun n=>2*Measure.real ν (cthickening (U.radius n) K \ K)) atTop (𝓝 (0:ℝ)) := by
    have h : Tendsto (fun n=>2*Measure.real ν (cthickening (U.radius n) K \ K)) atTop (𝓝 ((2:ℝ)*0)) :=
      tendsto_const_nhds.mul hT
    simpa only [mul_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _=>?_ ) (fun n=>?_ )
  · exact integral_nonneg (fun _=>sq_nonneg _)
  · exact (native_hofer_CR_compact_indicator_squared_error_le K hK (U.kernel n) (U.nonneg n)
      (U.unit_integral n) (U.radius n) (fun _ hx=>U.support_bound n (subset_closure hx))).2

theorem native_hofer_CR_compact_vector_indicator_strong_squared_L2
    (U : NativeHoferCRMollifierSequence) (K : Set P) (hK : IsCompact K) (c : W) :
    let q := K.indicator (fun _=>c)
    (∀ n,MemLp (fun x=>nativeHoferCRWholeKernel q (U.kernel n) x-q x) 2 ν) ∧
    Tendsto (fun n=>∫ x,‖nativeHoferCRWholeKernel q (U.kernel n) x-q x‖^2 ∂ν) atTop (𝓝 0) := by
  dsimp only
  let q : P→W := K.indicator (fun _=>c)
  let i := K.indicator (1:P→ℝ)
  have hq : MemLp q 2 ν := memLp_indicator_const 2 hK.measurableSet c (Or.inr hK.measure_ne_top)
  refine ⟨fun n=>?_,?_⟩
  · have hConv := native_hofer_CR_whole_L2_kernel_Young q hq (U.kernel n)
      (integrable_of_integral_eq_one (U.unit_integral n))
    exact hConv.2.1.sub hq
  · have hFactor (n : ℕ) :
      (∫ x,‖nativeHoferCRWholeKernel q (U.kernel n) x-q x‖^2 ∂ν)=
      (∫ x,‖nativeHoferCRScalarIndicatorKernel K (U.kernel n) x-i x‖^2 ∂ν)*‖c‖^2 := by
      rw [←integral_mul_const]
      apply integral_congr_ae (ae_of_all _ (fun x=>?_))
      have hi : q x=i x • c := by
        by_cases hx : x∈K <;> simp [q,i,hx]
      rw [native_hofer_CR_vector_indicator_kernel_factor K hK.measurableSet,hi,
        ←sub_smul,norm_smul,mul_pow]
    have h := (native_hofer_CR_compact_scalar_indicator_strong_squared_L2 U K hK).mul_const (‖c‖^2)
    refine (show Tendsto (fun n=>(∫ x,‖nativeHoferCRScalarIndicatorKernel K (U.kernel n) x-
      i x‖^2 ∂ν)*‖c‖^2) atTop (𝓝 0) from by simpa only [zero_mul] using h).congr' ?_
    exact Eventually.of_forall (fun n=>(hFactor n).symm)

#print axioms native_hofer_CR_exists_actual_concentrating_unit_kernels
#print axioms native_hofer_CR_compact_closed_shell_volume_tendsto_zero
#print axioms native_hofer_CR_compact_scalar_indicator_strong_squared_L2
#print axioms native_hofer_CR_compact_vector_indicator_strong_squared_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary

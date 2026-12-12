import CannasHarness.Chapter30ActualRegularSourcePushforwardAC
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
open CannasHarness.Smooth.Ch30DirectRegularSource
namespace RawCh30DirectRegularSource

section Original
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- Literal original chart density, no wrapper premise named AC. -/
theorem raw_actual_density_input_and_whole_measure_split
    (μ : M → F) (hμ : ContMDiff IE IF ∞ μ) (η : Measure M)
    (κ : Measure E) [Measure.IsAddHaarMeasure κ] (ρ : M → E → ℝ≥0∞)
    (hρ : ∀ p : M, ∀ U : Set E, MeasurableSet U → U⊆(chartAt E p).target →
      η ((chartAt E p).symm '' U) = ∫⁻ y in U, ρ p y ∂κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν] :
    let R : Set M := {p | Surjective (mfderiv IE IF μ p : E →L[ℝ] F)}
    IsOpen R ∧ Measure.map μ η=Measure.map μ (η.restrict R)+Measure.map μ (η.restrict Rᶜ) ∧
      Measure.map μ (η.restrict R) ≪ ν :=
  ⟨actual_native_regular_source_open μ hμ, actual_native_regular_critical_pushforward_add μ hμ η,
    actual_native_regular_source_pushforward_ac_of_local_density μ hμ η κ ρ hρ ν⟩

theorem raw_actual_all_rank_regular_values_restriction
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ) (η : Measure M)
    (κ : Measure E) [Measure.IsAddHaarMeasure κ] (hη : NativeChartHaarAC η κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (V : Set F) (hV : MeasurableSet V)
    (hReg : ∀ p : M, μ p∈V → Surjective (mfderiv IE IF μ p : E →L[ℝ] F)) :
    (Measure.map μ η).restrict V =
      (Measure.map μ (η.restrict {p | Surjective (mfderiv IE IF μ p : E →L[ℝ] F)})).restrict V ∧
      (Measure.map μ η).restrict V ≪ ν :=
  actual_native_regular_value_restriction_eq_and_ac μ hμ η κ hη ν V hV
    (fun p hp => hReg p hp)

theorem raw_actual_conditional_ac_singular_split
    (μ : M→F) (hμ : ContMDiff IE IF ∞ μ) (η : Measure M)
    (κ : Measure E) [Measure.IsAddHaarMeasure κ] (hη : NativeChartHaarAC η κ)
    (ν : Measure F) [Measure.IsAddHaarMeasure ν]
    (hCritImage : ν (μ '' {p | ¬Surjective (mfderiv IE IF μ p : E →L[ℝ] F)})=0) :
    (Measure.map μ (η.restrict {p | ¬Surjective (mfderiv IE IF μ p : E →L[ℝ] F)}) ⟂ₘ ν) ∧
    ((Measure.map μ η ≪ ν) ↔ η {p | ¬Surjective (mfderiv IE IF μ p : E →L[ℝ] F)}=0) :=
  actual_native_whole_pushforward_ac_iff_critical_source_null_when_image_null μ hμ η κ hη ν hCritImage
end Original

section Calibration
def rawRamp (x : ℝ) : ℝ := x*Real.smoothTransition x

private theorem rawRamp_native_smooth : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ rawRamp :=
  (contDiff_id.mul Real.smoothTransition.contDiff).contMDiff

private theorem rawRamp_eq_self {x : ℝ} (h : 1≤x) : rawRamp x=x := by
  simp only [rawRamp, Real.smoothTransition.one_of_one_le h, mul_one]

private theorem rawRamp_eq_zero {x : ℝ} (h : x≤0) : rawRamp x=0 := by
  simp only [rawRamp, Real.smoothTransition.zero_of_nonpos h, mul_zero]

/-- For an actual finite, locally Haar-AC source the regular-source
pushforward has positive mass and is AC, but the actual total
pushforward has a positive atom and is not AC. -/
theorem raw_finite_ramp_regular_part_ac_but_whole_not_ac :
    let η := (volume : Measure ℝ).restrict (Ioo (-2) 3)
    let R := {p : ℝ | Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) rawRamp p : ℝ →L[ℝ] ℝ)}
    η univ < (⊤ : ℝ≥0∞) ∧ (Measure.map rawRamp (η.restrict R) ≪ volume) ∧
      0 < (Measure.map rawRamp (η.restrict R)) (Ioo 1 2) ∧
      ¬ (Measure.map rawRamp η ≪ volume) := by
  let U := Ioo (-2:ℝ) 3
  let η := (volume : Measure ℝ).restrict U
  let R := actualNativeRegularSource (E:=ℝ) rawRamp
  let P := Ioo (1:ℝ) 2
  let N := Ioo (-1:ℝ) 0
  have hη : NativeChartHaarAC η (volume : Measure ℝ) := by
    intro p S _hSm _hSt hS0
    rw [chartAt_self_eq]
    change η (id '' S)=0
    rw [image_id]
    exact (Measure.restrict_le_self : η≤(volume : Measure ℝ)).absolutelyContinuous hS0
  have hmf : Measurable rawRamp := rawRamp_native_smooth.continuous.measurable
  have hηOn (T : Set ℝ) (hT : MeasurableSet T) (htU : T⊆U) : η T=volume T := by
    change ((volume : Measure ℝ).restrict U) T=volume T
    rw [Measure.restrict_apply hT,Set.inter_eq_self_of_subset_left htU]
  have hPos (a b : ℝ) (h : a<b) : 0 < (volume : Measure ℝ) (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
  have hReg (x : ℝ) (hx : x∈P) : x∈R := by
    have he : rawRamp =ᶠ[𝓝 x] (id : ℝ→ℝ) := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      exact rawRamp_eq_self hy.le
    change Surjective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) rawRamp x : ℝ→L[ℝ]ℝ)
    rw [mfderiv_eq_fderiv,he.fderiv_eq,(hasFDerivAt_id x).fderiv]
    exact fun y => ⟨y,rfl⟩
  change η univ < (⊤ : ℝ≥0∞) ∧ (Measure.map rawRamp (η.restrict R) ≪ volume) ∧
      0 < (Measure.map rawRamp (η.restrict R)) P ∧ ¬ (Measure.map rawRamp η ≪ volume)
  refine ⟨?_,actual_native_regular_source_pushforward_ac rawRamp rawRamp_native_smooth
    η volume hη volume,?_,?_⟩
  · change ((volume : Measure ℝ).restrict U) univ<(⊤ : ℝ≥0∞)
    rw [Measure.restrict_apply_univ,show U=Ioo (-2:ℝ) 3 from rfl,Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  · have hPm : MeasurableSet P := isOpen_Ioo.measurableSet
    rw [Measure.map_apply hmf hPm,Measure.restrict_apply (hmf hPm)]
    have hPu : P⊆U := fun _ hp => ⟨(by norm_num : (-2:ℝ)<1).trans hp.1,hp.2.trans (by norm_num)⟩
    have hPS : P⊆(rawRamp ⁻¹' P)∩R := by
      intro x hx
      exact ⟨show rawRamp x∈P from (rawRamp_eq_self hx.1.le).symm ▸ hx,hReg x hx⟩
    exact ((hηOn P hPm hPu).symm ▸ hPos 1 2 (by norm_num) : 0<η P).trans_le (measure_mono hPS)
  · intro hAC
    have hZ : (Measure.map rawRamp η) ({0}:Set ℝ)=0 :=
      hAC (Real.volume_singleton (a:=0))
    rw [Measure.map_apply hmf (measurableSet_singleton _)] at hZ
    have hNu : N⊆U := fun _ hp => ⟨(by norm_num : (-2:ℝ)< -1).trans hp.1,hp.2.trans (by norm_num)⟩
    have hNrc : N⊆rawRamp ⁻¹' ({0}:Set ℝ) := by
      intro x hx
      change rawRamp x=0
      exact rawRamp_eq_zero hx.2.le
    have hηN : η N=0 := measure_mono_null hNrc hZ
    rw [hηOn N isOpen_Ioo.measurableSet hNu] at hηN
    exact (hPos (-1) 0 (by norm_num)).ne' hηN
end Calibration

#print axioms raw_actual_density_input_and_whole_measure_split
#print axioms raw_actual_all_rank_regular_values_restriction
#print axioms raw_actual_conditional_ac_singular_split
#print axioms raw_finite_ramp_regular_part_ac_but_whole_not_ac
end RawCh30DirectRegularSource

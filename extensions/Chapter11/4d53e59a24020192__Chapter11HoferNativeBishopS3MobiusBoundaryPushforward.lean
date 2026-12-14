import CannasHarness.Chapter11HoferNativeBishopS3MobiusBoundaryCayleyAction
import CannasHarness.Chapter11HoferNativeBishopCommonAngleMeasureBudget

/-! The positive Borel boundary action itself is transported, not only
its total. The change of variables uses the true original circle measure,
so the omitted point of one Cayley chart is not an extra hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Function Complex Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "pn" => nativeBishopS3EscapingMobiusParameter
local notation "arc" => nativeHoferOriginalCayleySeamArc 1 2 (1:ℂ)
local notation "move" => nativeBishopS3ActualMobiusSourceMove

private theorem native_bishop_true_one_dimensional_dilation_pushes_action
    {c : ℝ} (hc : 0<c) (g : ℝ→ℝ) :
    let d := fun t : ℝ=>c*t
    Measure.map d ((volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (c*g (d t))))=
      (volume : Measure ℝ).withDensity (fun s=>ENNReal.ofReal (g s)) := by
  let d := fun t : ℝ=>c*t
  have hm : Measurable d := (continuous_const.mul continuous_id).measurable
  have hI : Injective d := fun _ _ h=>mul_left_cancel₀ hc.ne' h
  refine Measure.ext fun V hV=>?_
  let W := d ⁻¹' V
  have hW : MeasurableSet W := hm hV
  have hImage : d '' W=V := by
    ext s
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ht
    · intro hs
      have he : d (s/c)=s := by
        change c*(s/c)=s
        exact mul_div_cancel₀ _ hc.ne'
      exact ⟨s/c,show d (s/c)∈V from he.symm ▸ hs,he⟩
  change Measure.map d ((volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (c*g (d t)))) V=
    (volume : Measure ℝ).withDensity (fun s=>ENNReal.ofReal (g s)) V
  rw [Measure.map_apply hm hV,withDensity_apply _ hW,withDensity_apply _ hV]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f:=d) (f':=fun _=>c) hW
    (fun _ _=>(hasDerivAt_const_mul c).hasDerivWithinAt) hI.injOn (fun s=>ENNReal.ofReal (g s))
  rw [hImage] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr
  intro t
  rw [abs_of_pos hc,ENNReal.ofReal_mul hc.le]

theorem native_bishop_scaled_disk_mobius_borel_measurable (p a : ℝ) :
    Measurable (nativeBishopScaledDiskMobius p a) := by
  have hD : Continuous (nativeCayleyDenom p) := continuous_const.sub (continuous_const.mul continuous_id)
  have hN : Continuous (fun w : ℂ=>w-(p:ℂ)) := continuous_id.sub continuous_const
  have hF : Measurable (fun w : ℂ=>(a:ℂ)*nativeBishopUnitMobius p w) :=
    measurable_const.mul (hN.measurable.div hD.measurable)
  exact (CE).continuous.measurable.comp (hF.comp (CE).symm.continuous.measurable)

theorem native_bishop_S3_actual_boundary_contact_measure_moves_on_true_Cayley_circle
    (n : ℕ) :
    Measure.map (move n) (nativeHoferOriginalCircleContactMeasure α ((F).projection n) arc)=
      nativeHoferOriginalCircleContactMeasure α ((G).projection n) arc := by
  let k := nativeBishopRealMobiusPositiveCayleyScale (pn n)
  let d := fun t : ℝ=>k*t
  let U := nativeHoferOriginalArcContactDensity α ((F).projection n) arc
  let V := nativeHoferOriginalArcContactDensity α ((G).projection n) arc
  let μ := (volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (U t))
  let ν := (volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (V t))
  have hp := (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
  have hk : 0<k := native_bishop_unit_mobius_positive_cayley_scale hp
  have hD : Measurable d := (continuous_const.mul continuous_id).measurable
  have hMove : Measurable (move n) := native_bishop_scaled_disk_mobius_borel_measurable _ _
  have h₀ := actual_native_bishop_original_Cayley_seam_arc_positive_orientation
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num) (1:ℂ) norm_one
  have hArc : Measurable arc :=
    (continuous_iff_continuousAt.mpr fun t=>(h₀.2.2.2 t).2.continuousAt).measurable
  have hTop : (move n)∘arc=arc∘d := funext (native_bishop_real_mobius_source_intertwines_true_cayley hp)
  have hU : U=fun t=>k*V (d t) :=
    funext (native_bishop_S3_true_mobius_boundary_action_density_positive_Cayley_dilation n)
  have hμ : Measure.map d μ=ν := by
    change Measure.map d ((volume : Measure ℝ).withDensity (fun t=>ENNReal.ofReal (U t)))=ν
    rw [hU]
    exact native_bishop_true_one_dimensional_dilation_pushes_action hk V
  change Measure.map (move n) (Measure.map arc μ)=Measure.map arc ν
  rw [Measure.map_map hMove hArc,hTop,←Measure.map_map hArc hD,hμ]

theorem native_bishop_S3_actual_fixed_angle_boundary_action_pushforward (n : ℕ) :
    Measure.map (move n) (nativeHoferOriginalFixedAngleCircleMeasure α ((F).projection n) 1)=
      nativeHoferOriginalFixedAngleCircleMeasure α ((G).projection n) 1 := by
  have hF := actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure α native_hofer_S3_standard_alpha_smooth ((F).projection n)
    ((F).isOpen_neighborhood n) ((F).projection_smooth n)
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num)
    ((F).roundClosed_subset n) (1:ℂ) norm_one
  have hG := actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure α native_hofer_S3_standard_alpha_smooth ((G).projection n)
    ((G).isOpen_neighborhood n) ((G).projection_smooth n)
    (show (0:ℝ)<1 by norm_num) (show (0:ℝ)<2 by norm_num)
    ((G).roundClosed_subset n) (1:ℂ) norm_one
  rw [←hF,←hG]
  exact native_bishop_S3_actual_boundary_contact_measure_moves_on_true_Cayley_circle n

theorem native_bishop_S3_actual_same_target_contact_measure (n : ℕ) :
    Measure.map ((F).projection n) (nativeHoferOriginalFixedAngleCircleMeasure α ((F).projection n) 1)=
      Measure.map ((G).projection n) (nativeHoferOriginalFixedAngleCircleMeasure α ((G).projection n) 1) := by
  have hM : Measurable (move n) := native_bishop_scaled_disk_mobius_borel_measurable _ _
  have hG : Measurable ((G).projection n) := by
    have hEq : (G).projection n=nativeHoferS3PlaneProjection∘
        (fun z : P=>CE (((nativeBishopS3ShrinkingMobiusRadius n:ℝ):ℂ)*((CE).symm z))) := by
      funext z
      change nativeHoferS3PlaneProjection ((G).filling n z)=_
      rw [native_bishop_S3_radial_rows_literal_filling]
      rfl
    rw [hEq]
    exact native_hofer_S3_plane_projection_smooth.continuous.measurable.comp
      ((CE).continuous.measurable.comp (measurable_const.mul (CE).symm.continuous.measurable))
  have hFG : (F).projection n=((G).projection n)∘(move n) :=
    funext (native_bishop_S3_actual_mobius_projection_eq_radial_on_true_moved_source n)
  let μ := nativeHoferOriginalFixedAngleCircleMeasure α ((F).projection n) 1
  calc
    Measure.map ((F).projection n) μ = Measure.map (((G).projection n)∘(move n)) μ :=
      congrArg (fun u=>Measure.map u μ) hFG
    _=Measure.map ((G).projection n) (Measure.map (move n) μ) := (Measure.map_map hG hM).symm
    _=_ := by rw [show Measure.map (move n) μ=
      nativeHoferOriginalFixedAngleCircleMeasure α ((G).projection n) 1 from
        native_bishop_S3_actual_fixed_angle_boundary_action_pushforward n]

#print axioms native_bishop_scaled_disk_mobius_borel_measurable
#print axioms native_bishop_S3_actual_boundary_contact_measure_moves_on_true_Cayley_circle
#print axioms native_bishop_S3_actual_fixed_angle_boundary_action_pushforward
#print axioms native_bishop_S3_actual_same_target_contact_measure
end CannasHarness.Smooth.Ch11HoferNativeBubble

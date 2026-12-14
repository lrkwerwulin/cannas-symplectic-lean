import CannasHarness.Chapter11HoferNativeLemma20ActualNonzeroC0Continuation
import CannasHarness.Chapter11HoferNativeLemma20ActualRadialRoundEmbedding
import CannasHarness.Chapter11HoferNativeBishopS3MarkedUndoGeometricImages

/-! Literal radial Bishop seed and a genuine C⁰ fixed-filling
continuation. Winding +1 is proved at the seed; the passage to
another family still requires the actual nonzero homotopy. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy
  Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "J₀" => (Icc (0:ℝ) 1)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "k" => nativeHoferTurn
local notation "ce" => Complex.equivRealProdCLM
local notation "rad" => nativeBishopS3ActualZeroParameterRadialRows
local notation "ρ" => nativeBishopS3ShrinkingMobiusRadius

theorem native_hofer_regular_boundary_integral_gives_actual_angle_class {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0) :
    nativeHoferBoundaryHasActualAngleIncrement q (nativeHoferLoopActualWinding q dq) := by
  refine ⟨nativeHoferLoopActualAngleLift q dq,?_,
    fun t _=>native_hofer_loop_actual_angle_lift_gives_true_phase hq hc hN t,
    native_hofer_loop_actual_winding_eq_angle_increment hq hc hN⟩
  exact (continuous_iff_continuousAt.mpr
    (fun t=>(native_hofer_loop_actual_angle_lift_derivative hq hc hN t).continuousAt)).continuousOn

theorem native_hofer_regular_boundary_integral_equals_actual_angle_class {q dq : ℝ→ℂ}
    (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq) (hN : ∀ t,q t≠0)
    {m : ℝ} (hm : nativeHoferBoundaryHasActualAngleIncrement q m) :
    nativeHoferLoopActualWinding q dq=m :=
  native_hofer_boundary_actual_angle_increment_unique (fun t _=>hN t)
    (native_hofer_regular_boundary_integral_gives_actual_angle_class hq hc hN) hm

theorem native_hofer_actual_unit_period_nonzero_on_real_of_one_turn {f : ℝ→ℂ}
    (hp : Function.Periodic f 1) (hN : ∀ t∈J₀,f t≠0) (t : ℝ) :
    f t≠0 := by
  have hT := (hp.int_mul ⌊t⌋) (Int.fract t)
  rw [mul_one,Int.fract_add_floor] at hT
  rw [hT]
  exact hN (Int.fract t) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem native_hofer_actual_round_circle_complex_phase (r t : ℝ) :
    (ce).symm (nativeHoferCircle r t)=
      (r:ℂ)*Complex.exp (((k*t-Real.pi:ℝ):ℂ)*Complex.I) := by
  let a := k*t-Real.pi
  have h1 : (nativeHoferCircle r t).1=r*Real.cos a := rfl
  have h2 : (nativeHoferCircle r t).2=r*Real.sin a := rfl
  change (ce).symm (nativeHoferCircle r t)=(r:ℂ)*Complex.exp ((a:ℂ)*Complex.I)
  rw [Complex.equivRealProdCLM_symm_apply,h1,h2]
  apply Complex.ext
  · rw [Complex.add_re,Complex.mul_re,Complex.mul_re,Complex.exp_ofReal_mul_I_re]
    change r*Real.cos a+(r*Real.sin a*0-0*1)=r*Real.cos a-0*(Complex.exp ((a:ℂ)*Complex.I)).im
    ring
  · rw [Complex.add_im,Complex.mul_im,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    change 0+(r*Real.sin a*1+0*0)=r*Real.sin a+0*(Complex.exp ((a:ℂ)*Complex.I)).re
    ring

theorem native_hofer_actual_radial_Bishop_seed_literal_phase (n : ℕ) (t : ℝ) :
    nativeHoferRadialActualFillingPath ((rad).filling n) 1 t=
      (ρ n:ℂ)*Complex.exp (((k*t-Real.pi:ℝ):ℂ)*Complex.I) := by
  change (ce).symm ((rad).filling n (nativeHoferCircle 1 t))=_
  rw [native_bishop_S3_radial_rows_literal_filling,Complex.equivRealProdCLM.symm_apply_apply,
    native_hofer_actual_round_circle_complex_phase,Complex.ofReal_one,one_mul]

theorem native_hofer_actual_radial_Bishop_seed_winding_angle_increment_one (n : ℕ) :
    nativeHoferBoundaryHasActualAngleIncrement (nativeHoferRadialActualFillingPath ((rad).filling n) 1) 1 := by
  let q := nativeHoferRadialActualFillingPath ((rad).filling n) 1
  let θ := fun t : ℝ=>k*t-Real.pi
  have hθ : Continuous θ := (continuous_const.mul continuous_id).sub continuous_const
  have hRep (t : ℝ) : q t=(ρ n:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I) :=
    native_hofer_actual_radial_Bishop_seed_literal_phase n t
  have hNorm (t : ℝ) : ‖q t‖=ρ n := by
    rw [hRep,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (native_bishop_S3_shrinking_mobius_radius_pos n),Complex.norm_exp_ofReal_mul_I,mul_one]
  refine ⟨θ,hθ.continuousOn,fun t _=>?_,?_⟩
  · rw [hNorm]
    exact hRep t
  · change k*1-Real.pi-(k*0-Real.pi)=(2*Real.pi)*1
    unfold nativeHoferTurn
    ring

theorem actual_native_bishop_radial_nonzero_C0_homotopy_from_seed_winding_one
    {X : SmoothVectorField E₃ S} {J : S→E₃→L[ℝ]E₃} {K : Set P}
    (F : ℝ→NativeFixedCharacteristicBishopFamily α X J 1 ι K) (n n₀ : ℕ)
    (hStart : EqOn
      (nativeHoferRadialActualFillingPath ((F 0).filling n) 1)
      (nativeHoferRadialActualFillingPath ((rad).filling n₀) 1) J₀)
    (hCont : ContinuousOn (fun z : ℝ×ℝ=>nativeHoferRadialActualFillingPath ((F z.1).filling n) 1 z.2)
      (J₀×ˢJ₀))
    (hN : ∀ s∈J₀,∀ t∈J₀,nativeHoferRadialActualFillingPath ((F s).filling n) 1 t≠0)
    (s : ℝ) (hs : s∈J₀) :
    nativeHoferLoopActualWinding (nativeHoferRadialActualFillingPath ((F s).filling n) 1)
      (nativeHoferRadialActualFillingPathVelocity ((F s).filling n) 1)=1 := by
  let q := fun s=>nativeHoferRadialActualFillingPath ((F s).filling n) 1
  have hPer (s : ℝ) : Function.Periodic (q s) 1 :=
    native_hofer_actual_radial_filling_loop_is_one_periodic ((F s).filling n) 1
  have hLoop (s : ℝ) (_hs : s∈J₀) : q s 1=q s 0 := by
    simpa only [zero_add] using hPer s 0
  have hC0 : nativeHoferBoundaryHasActualAngleIncrement (q 0) 1 := by
    obtain ⟨θ,hθ,hq,hstep⟩ := native_hofer_actual_radial_Bishop_seed_winding_angle_increment_one n₀
    refine ⟨θ,hθ,fun t ht=>?_,hstep⟩
    change nativeHoferRadialActualFillingPath ((F 0).filling n) 1 t=
      (‖nativeHoferRadialActualFillingPath ((F 0).filling n) 1 t‖:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I)
    rw [hStart ht]
    exact hq t ht
  have hClass := (native_hofer_actual_C0_nonzero_boundary_homotopy_preserves_angle_class
    isCompact_Icc isPreconnected_Icc q hCont hLoop hN (left_mem_Icc.mpr zero_le_one) hs 1).mp hC0
  have hV (t : ℝ) : nativeHoferCircle 1 t∈(F s).neighborhood n :=
    (F s).roundClosed_subset n (native_hofer_circle_in_closed_disk 1 t)
  exact native_hofer_regular_boundary_integral_equals_actual_angle_class
    (fun t=>native_hofer_radial_actual_complex_filling_velocity
      ((F s).isOpen_neighborhood n) ((F s).filling_smooth n) (hV t))
    (native_hofer_radial_actual_complex_filling_velocity_continuous
      ((F s).isOpen_neighborhood n) ((F s).filling_smooth n) hV)
    (native_hofer_actual_unit_period_nonzero_on_real_of_one_turn (hPer s) (hN s hs)) hClass

#print axioms native_hofer_regular_boundary_integral_gives_actual_angle_class
#print axioms native_hofer_regular_boundary_integral_equals_actual_angle_class
#print axioms native_hofer_actual_unit_period_nonzero_on_real_of_one_turn
#print axioms native_hofer_actual_round_circle_complex_phase
#print axioms native_hofer_actual_radial_Bishop_seed_literal_phase
#print axioms native_hofer_actual_radial_Bishop_seed_winding_angle_increment_one
#print axioms actual_native_bishop_radial_nonzero_C0_homotopy_from_seed_winding_one
end CannasHarness.Smooth.Ch11HoferNativeBubble

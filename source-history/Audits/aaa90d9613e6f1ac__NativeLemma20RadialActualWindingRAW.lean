import CannasHarness.Chapter11HoferNativeLemma20ActualRadialRoundEmbedding

/-! Literal logarithmic derivative and actual source-boundary
embedding checks, with the winding premise stated as an integral. -/
set_option autoImplicit false
set_option warningAsError true
open Set Filter Function Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeStandardS3 CannasHarness.Smooth.Ch11ActualStandardS3Radial
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "e" => Complex.equivRealProdCLM.symm
local notation "k" => (2*Real.pi)

theorem rawActualHofer1993Lemma20PositiveAngleLift
    {q dq : ℝ→ℂ} (hq : ∀ t,HasDerivAt q (dq t) t) (hc : Continuous dq)
    (hN : ∀ t,q t≠0) (hPer : Function.Periodic q 1)
    (hPos : ∀ t,0<(dq t/q t).im)
    (hWind : (∫ t in (0:ℝ)..1,(dq t/q t).im)=k) :
    ∃ θ : ℝ→ℝ,
      (∀ t,HasDerivAt θ (dq t/q t).im t) ∧
      (∀ t,q t=(‖q t‖:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I)) ∧
      (∀ t,θ (t+1)=θ t+k) ∧ StrictMono θ ∧ InjOn q (Ioc (0:ℝ) 1) := by
  have hW : nativeHoferLoopActualWinding q dq=1 := by
    change (∫ t in (0:ℝ)..1,(dq t/q t).im)/k=1
    rw [hWind,div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)]
  refine ⟨nativeHoferLoopActualAngleLift q dq,
    native_hofer_loop_actual_angle_lift_derivative hq hc hN,
    native_hofer_loop_actual_angle_lift_gives_true_phase hq hc hN,?_,
    native_hofer_loop_positive_angular_derivative_strict_mono hq hc hN hPos,
    native_hofer_loop_positive_winding_one_actual_loop_injOn hq hc hN hPos hW⟩
  intro t
  rw [native_hofer_loop_actual_angle_lift_monodromy hq hc hN hPer,hW,mul_one]

theorem rawActualHofer1993Lemma20RadialBishopRoundBoundaryEmbedding
    {X : SmoothVectorField E₃ S} {J : S→E₃→L[ℝ]E₃} {K : Set P} {r : ℝ}
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : (α).IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (n : ℕ)
    (hNC : ∃ x∈nativeHoferRoundClosedDisk r,∃ y∈nativeHoferRoundClosedDisk r,
      (F.height n x,F.projection n x)≠(F.height n y,F.projection n y))
    (hWind : (∫ t in (0:ℝ)..1,(
      e (fderiv ℝ (F.filling n) (nativeHoferCircle r t) (nativeHoferCircleVelocity r t))/
      e (F.filling n (nativeHoferCircle r t))).im)=k) :
    IsEmbedding (fun z : nativeRoundBoundary r=>F.projection n z.val) := by
  apply actual_native_hofer_lemma20_actual_radial_bishop_boundary_winding_one_embedded F hr hα hX hPos n hNC
  change (∫ t in (0:ℝ)..1,(
      e (fderiv ℝ (F.filling n) (nativeHoferCircle r t) (nativeHoferCircleVelocity r t))/
      e (F.filling n (nativeHoferCircle r t))).im)/k=1
  rw [hWind,div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero)]

#check native_hofer_loop_winding_one_crosses_each_actual_positive_ray_at_most_once
#print axioms rawActualHofer1993Lemma20PositiveAngleLift
#print axioms rawActualHofer1993Lemma20RadialBishopRoundBoundaryEmbedding
#print axioms native_hofer_S3_actual_radial_log_derivative_exact

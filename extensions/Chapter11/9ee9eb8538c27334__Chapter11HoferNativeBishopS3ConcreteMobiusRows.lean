import CannasHarness.Chapter11HoferNativeBishopS3ActualMobiusDisjointLift

/-! A concrete shrinking sequence in the genuine fixed standard
sphere filling. The source Möbius parameters approach the unit
endpoint. Actual observations collapse uniformly on the entire
closed source disk. No gradient estimate is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "K" => nativeHoferRoundClosedDisk 1

def nativeBishopS3ShrinkingMobiusRadius (n : ℕ) : ℝ := 1/((n:ℝ)+2)

def nativeBishopS3EscapingMobiusParameter (n : ℕ) : ℝ :=
  1-(nativeBishopS3ShrinkingMobiusRadius n)^3

local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter

theorem native_bishop_S3_shrinking_mobius_radius_pos (n : ℕ) : 0<e n := by
  unfold nativeBishopS3ShrinkingMobiusRadius
  positivity

theorem native_bishop_S3_shrinking_mobius_radius_lt_one (n : ℕ) : e n<1 := by
  unfold nativeBishopS3ShrinkingMobiusRadius
  have h : 1<(n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
  exact (div_lt_one (zero_lt_one.trans h)).mpr h

theorem native_bishop_S3_shrinking_mobius_radius_strictAnti : StrictAnti e := by
  intro n m h
  have hh : (n:ℝ)<(m:ℝ) := by exact_mod_cast h
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith only [hh])

theorem native_bishop_S3_escaping_mobius_parameter_unit_open (n : ℕ) :
    0<p n ∧ p n<1 ∧ |p n|<1 := by
  have hPos := native_bishop_S3_shrinking_mobius_radius_pos n
  have hLt := native_bishop_S3_shrinking_mobius_radius_lt_one n
  have hC : (e n)^3<1 := pow_lt_one₀ hPos.le hLt (by decide)
  have hD : 0<(e n)^3 := pow_pos hPos _
  have ha : 0<p n := sub_pos.mpr hC
  have hb : p n<1 := sub_lt_self _ hD
  exact ⟨ha,hb,by rwa [abs_of_pos ha]⟩

theorem native_bishop_S3_shrinking_mobius_parameters_tend :
    Tendsto e atTop (𝓝 0) ∧ Tendsto p atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hE : Tendsto e atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hN).congr (fun n=>?_ )
    change ((n:ℝ)+2)⁻¹=1/((n:ℝ)+2)
    rw [one_div]
  refine ⟨hE,?_⟩
  have hP : Tendsto (fun n=>1-(e n)^3) atTop (𝓝 ((1:ℝ)-0^3)) :=
    tendsto_const_nhds.sub (hE.pow 3)
  change Tendsto (fun n=>1-(e n)^3) atTop (𝓝 (1:ℝ))
  simpa only [show (0:ℝ)^3=0 by norm_num,sub_zero] using hP

def nativeBishopStandardS3ConcreteShrinkingMobiusFamily :
    NativeFixedCharacteristicBishopFamily actualWeinsteinStandardAlphaS3 nativeHoferStandardS3Reeb
      nativeHoferStandardS3J 1 nativeHoferS3PlaneProjection K :=
  nativeBishopStandardS3MobiusFamily e p native_bishop_S3_shrinking_mobius_radius_pos
    (fun n=>(native_bishop_S3_shrinking_mobius_radius_lt_one n).le)
    (fun n=>(native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2)

theorem native_bishop_S3_concrete_mobius_filling_norm_cap (n : ℕ) {z : P} (hz : z∈K) :
    ‖nativeBishopStandardS3ConcreteShrinkingMobiusFamily.filling n z‖≤e n := by
  let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let w := F.filling n z
  have h := (native_bishop_scaled_mobius_true_closed_and_circle
    (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.2
    (native_bishop_S3_shrinking_mobius_radius_pos n)).1 hz
  change nativeHoferRadiusSq w≤(e n)^2 at h
  have hW : ‖Complex.equivRealProdCLM.symm w‖≤e n := by
    rw [native_round_radius_sq_of_prod] at h
    exact (sq_le_sq₀ (norm_nonneg _) (native_bishop_S3_shrinking_mobius_radius_pos n).le).mp h
  change ‖w‖≤e n
  simp only [Prod.norm_def,Real.norm_eq_abs]
  apply max_le
  · exact (show |w.1|≤‖Complex.equivRealProdCLM.symm w‖ from
      Complex.abs_re_le_norm (Complex.equivRealProdCLM.symm w)).trans hW
  · exact (show |w.2|≤‖Complex.equivRealProdCLM.symm w‖ from
      Complex.abs_im_le_norm (Complex.equivRealProdCLM.symm w)).trans hW

theorem native_bishop_S3_concrete_mobius_actual_observations_uniformly_collapse :
    let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
    TendstoUniformlyOn (fun n z=>(F.height n z,(F.projection n z).val))
      (fun _ : P=>((0:ℝ),nativeHoferS3PlaneAmbient (0:P))) atTop K := by
  let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let o := fun z : P=>(nativeHoferS3PlaneHeight z,nativeHoferS3PlaneAmbient z)
  let s := fun n=>nativeBishopS3UnitBoundaryTranslation (e n)
  have ho : ContinuousAt o (0:P) :=
    (native_hofer_S3_plane_height_smooth.continuous.prodMk native_hofer_S3_plane_ambient_smooth.continuous).continuousAt
  have hO : o (0:P)=(0,nativeHoferS3PlaneAmbient (0:P)) := by
    simp [o,nativeHoferS3PlaneHeight,nativeHoferS3PlaneB]
  have hE := native_bishop_S3_shrinking_mobius_parameters_tend.1
  have hB : Tendsto (fun n=>1+(e n)^2) atTop (𝓝 (1:ℝ)) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add (hE.pow 2)
  have hs : Tendsto s atTop (𝓝 0) := by
    have hL : Tendsto (fun n=>Real.log (1+(e n)^2)) atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hB
    change Tendsto (fun n=>(1/4:ℝ)*Real.log (1+(e n)^2)) atTop (𝓝 0)
    simpa only [Real.log_one,mul_zero] using hL.const_mul (1/4:ℝ)
  apply (Metric.tendstoUniformlyOn_iff).mpr
  intro ε hε
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp ho (ε/2) (half_pos hε)
  filter_upwards [hE.eventually (Iio_mem_nhds hδ),Metric.tendsto_nhds.mp hs (ε/2) (half_pos hε)]
    with n hn hsN
  intro z hz
  let w := F.filling n z
  have hw : dist w (0:P)<δ := by
    rw [dist_zero_right]
    exact (native_bishop_S3_concrete_mobius_filling_norm_cap n hz).trans_lt hn
  have hFar : dist (o w) (o (0:P))<ε/2 := hNear hw
  have hShift : dist ((F.height n z,(F.projection n z).val) : ℝ×E₄) (o w) = |s n| := by
    rw [dist_eq_norm]
    change ‖((nativeHoferS3PlaneHeight w-s n-nativeHoferS3PlaneHeight w),
      nativeHoferS3PlaneAmbient w-nativeHoferS3PlaneAmbient w)‖=|s n|
    have hAlg : nativeHoferS3PlaneHeight w-s n-nativeHoferS3PlaneHeight w= -s n := by ring
    rw [hAlg,sub_self,Prod.norm_mk,norm_zero,norm_neg,Real.norm_eq_abs,max_eq_left (abs_nonneg _)]
  have hSmall : |s n|<ε/2 := by simpa only [Real.dist_eq,sub_zero] using hsN
  change dist ((0:ℝ),nativeHoferS3PlaneAmbient (0:P)) (F.height n z,(F.projection n z).val)<ε
  rw [dist_comm,←hO]
  exact (dist_triangle _ (o w) _).trans_lt (by linarith only [hFar,hShift,hSmall])

#print axioms native_bishop_S3_shrinking_mobius_radius_strictAnti
#print axioms native_bishop_S3_shrinking_mobius_parameters_tend
#print axioms nativeBishopStandardS3ConcreteShrinkingMobiusFamily
#print axioms native_bishop_S3_concrete_mobius_actual_observations_uniformly_collapse
end CannasHarness.Smooth.Ch11HoferNativeBubble

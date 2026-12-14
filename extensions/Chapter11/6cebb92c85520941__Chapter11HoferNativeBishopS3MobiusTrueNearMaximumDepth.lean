import CannasHarness.Chapter11HoferNativeBishopS3ActualMobiusOriginalSpeed
import CannasHarness.Chapter11HoferNativeBishopIntrinsicUnweightedSpeed
import CannasHarness.Chapter11HoferNativeCayleyExactSelectedDepth

/-! On the same explicit original standard sphere disk family, the
genuine boundary observation jet blows up. Every true retained-half
unweighted selection has original radial and metric boundary depth
bounded by a constant times the same shrinking filled radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle Complex
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S3" => NativeWeinsteinS3
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
local notation "F₀" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "p" => nativeBishopS3EscapingMobiusParameter
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "j" => (Subtype.val : S3→E₄)
local notation "G" => nativeBishopS3MobiusOriginalGradient

def nativeBishopS3MobiusDenominatorSize (n : ℕ) (z : P) : ℝ :=
  ‖1-(p n:ℂ)*Complex.equivRealProdCLM.symm z‖

theorem native_bishop_S3_mobius_original_denominator_bounds (n : ℕ) (z : P)
    (hz : z∈K) :
    let D := nativeBishopS3MobiusDenominatorSize n z
    0<1-p n ∧ 1-p n≤D ∧ 1-‖Complex.equivRealProdCLM.symm z‖≤D := by
  let w := Complex.equivRealProdCLM.symm z
  obtain ⟨hP,hLt,_⟩ := native_bishop_S3_escaping_mobius_parameter_unit_open n
  have hW : ‖w‖≤1 := by
    change nativeHoferRadiusSq z≤(1:ℝ)^2 at hz
    rw [native_round_radius_sq_of_prod] at hz
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hz
  have hD := norm_sub_norm_le (1:ℂ) ((p n:ℂ)*w)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP] at hD
  refine ⟨sub_pos.mpr hLt,(sub_le_sub_left ((mul_le_mul_of_nonneg_left hW hP.le).trans_eq (mul_one _)) 1).trans hD,?_⟩
  apply le_trans _ hD
  linarith only [mul_le_mul_of_nonneg_right hLt.le (norm_nonneg w)]

theorem native_bishop_S3_mobius_original_boundary_ray_multiplier_exact (n : ℕ) :
    ‖nativeBishopS3MobiusOriginalMultiplier n domainS‖= (1+p n)/(e n)^2 := by
  have hδ : 0<1-p n := sub_pos.mpr (native_bishop_S3_escaping_mobius_parameter_unit_open n).2.1
  have he : 0<e n := native_bishop_S3_shrinking_mobius_radius_pos n
  have hD : 1-p n=(e n)^3 := by unfold nativeBishopS3EscapingMobiusParameter; ring
  have hz : Complex.equivRealProdCLM.symm domainS=(1:ℂ) := by
    simp [domainS,Complex.equivRealProdCLM_symm_apply]
  rw [native_bishop_S3_mobius_literal_multiplier_norm,hz,mul_one,
    show (1:ℂ)-(p n:ℂ)=(((1-p n):ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have hFac : 1-(p n)^2=(1-p n)*(1+p n) := by ring
  rw [hFac,hD]
  field_simp [he.ne']

theorem actual_native_bishop_S3_mobius_original_boundary_gradient_diverges :
    Tendsto (fun n=>G n domainS) atTop atTop := by
  obtain ⟨c,hc,C,hC,hComp⟩ := actual_native_bishop_S3_mobius_original_gradient_comparable_to_actual_multiplier
  have hz : domainS∈K := by norm_num [nativeHoferRoundClosedDisk,nativeHoferRadiusSq,domainS]
  have hLow (n : ℕ) : c*((n:ℝ)+2)≤G n domainS := by
    have he : 0<e n := native_bishop_S3_shrinking_mobius_radius_pos n
    have hp := (native_bishop_S3_escaping_mobius_parameter_unit_open n).1
    have hn : 1≤(n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hSq : (n:ℝ)+2≤((n:ℝ)+2)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) ((zero_le_one.trans hn))]
    calc
      _≤c*(((n:ℝ)+2)^2) := mul_le_mul_of_nonneg_left hSq hc.le
      _=c*(1/(e n)^2) := by
        simp only [nativeBishopS3ShrinkingMobiusRadius,one_div,inv_pow,inv_inv]
      _≤c*((1+p n)/(e n)^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)) hc.le
      _≤_ := by
        rw [←native_bishop_S3_mobius_original_boundary_ray_multiplier_exact]
        exact (hComp n _ hz).1
  have hN : Tendsto (fun n : ℕ=>(n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono hLow (hN.const_mul_atTop hc)

theorem actual_native_bishop_S3_mobius_true_unweighted_nearmax_selection_exists :
    Nonempty (NativeHoferUnweightedDiskSelection 1 G) := by
  let family := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let s := nativeBishopAffineObservedSpeed (E:=E₃) j
  obtain ⟨hj,_,_⟩ := native_bishop_standard_S3_ambient_observation_is_smooth_embedding
  have hs : Continuous s := native_bishop_affine_observed_speed_continuous j hj
  have hG (n : ℕ) : ContinuousOn (G n) K :=
    (native_bubble_gradient_size_continuousOn (family.isOpen_neighborhood n) s hs _ _
      (family.projection_smooth n) (family.height_smooth n)).mono (family.roundClosed_subset n)
  exact native_hofer_unweighted_closed_disk_family_selection zero_lt_one G hG (fun _=>domainS)
    (fun _=>by norm_num [nativeHoferRoundClosedDisk,nativeHoferRadiusSq,domainS])
    actual_native_bishop_S3_mobius_original_boundary_gradient_diverges

private theorem native_bishop_mobius_nearmax_comparison_forces_scaled_denominator
    {c C u δ D : ℝ} (hc : 0<c) (hC : 0<C) (hu : 0<u) (hδ : 0<δ) (hD : 0<D)
    (h : (c*u/δ^2)/2<C*u/D^2) : D≤Real.sqrt (2*C/c)*δ := by
  have hSqδ : 0<δ^2 := sq_pos_of_pos hδ
  have hSqD : 0<D^2 := sq_pos_of_pos hD
  have hh : (c*u)/(2*δ^2)<C*u/D^2 := by
    simpa only [div_div, mul_comm _ (2:ℝ)] using h
  have hCross := (div_lt_div_iff₀ (mul_pos (by norm_num) hSqδ) hSqD).mp hh
  have hCore : c*D^2<2*C*δ^2 := (mul_lt_mul_iff_right₀ hu).mp (by nlinarith only [hCross])
  have hReal : 0≤2*C/c := by positivity
  apply (sq_le_sq₀ hD.le (mul_nonneg (Real.sqrt_nonneg _) hδ.le)).mp
  have hR : (Real.sqrt (2*C/c)*δ)^2=(2*C/c)*δ^2 := by rw [mul_pow,Real.sq_sqrt hReal]
  rw [hR]
  have hR' : (2*C/c)*δ^2=(2*C*δ^2)/c := by ring
  rw [hR']
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm (D^2) c] using hCore.le)

theorem actual_native_bishop_S3_mobius_every_true_nearmax_original_depth_vanishes
    (S : NativeHoferUnweightedDiskSelection 1 G) :
    ∃ M>0,∀ n,
      let k := n+S.tail
      let b := S.center n
      let d := nativeCayleyCenterDepth 1 (S.scale n) b
      0<d ∧ d≤M*e k ∧ nativeRoundBoundaryDist 1 b/S.scale n≤M*e k := by
  obtain ⟨c,hc,C,hC,hComp⟩ := actual_native_bishop_S3_mobius_original_gradient_comparable_to_actual_multiplier
  let R := Real.sqrt (2*C/c)
  have hR : 0<R := Real.sqrt_pos.mpr (by positivity)
  refine ⟨2*(R*C),by positivity,?_⟩
  intro n
  let k := n+S.tail
  let b := S.center n
  let δ := 1-p k
  let u := e k*(1-(p k)^2)
  let D := nativeBishopS3MobiusDenominatorSize k b
  let d := nativeCayleyCenterDepth 1 (S.scale n) b
  have hz : domainS∈K := by norm_num [nativeHoferRoundClosedDisk,nativeHoferRadiusSq,domainS]
  have hb := native_hofer_round_disk_subset_closed 1 (S.center_inside n)
  obtain ⟨hδ,hDδ,hRad⟩ := native_bishop_S3_mobius_original_denominator_bounds k b hb
  change 0<δ at hδ
  change δ≤D at hDδ
  change 1-‖Complex.equivRealProdCLM.symm b‖≤D at hRad
  obtain ⟨hp,hP,_⟩ := native_bishop_S3_escaping_mobius_parameter_unit_open k
  have hD : 0<D := hδ.trans_le hDδ
  have hu : 0<u := mul_pos (native_bishop_S3_shrinking_mobius_radius_pos k)
    (sub_pos.mpr (pow_lt_one₀ hp.le hP (by decide)))
  have hDenS : nativeBishopS3MobiusDenominatorSize k domainS=δ := by
    have hs : Complex.equivRealProdCLM.symm domainS=(1:ℂ) := by
      simp [domainS,Complex.equivRealProdCLM_symm_apply]
    unfold nativeBishopS3MobiusDenominatorSize
    rw [hs,mul_one,show (1:ℂ)-(p k:ℂ)=((δ:ℝ):ℂ) by dsimp [δ]; push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
  have hBase := (hComp k domainS hz).1
  rw [native_bishop_S3_mobius_literal_multiplier_norm] at hBase
  change c*(u/(nativeBishopS3MobiusDenominatorSize k domainS)^2)≤G k domainS at hBase
  rw [hDenS,←mul_div_assoc] at hBase
  have hGmax : G k domainS≤G k (S.maximum n) := S.exact_max n hz
  have hGret : G k (S.maximum n)/2<G k b := S.retained_half n
  have hGup := (hComp k b hb).2
  rw [native_bishop_S3_mobius_literal_multiplier_norm] at hGup
  change G k b≤C*(u/D^2) at hGup
  rw [←mul_div_assoc] at hGup
  have hComp' : (c*u/δ^2)/2<C*u/D^2 :=
    ((div_le_div_of_nonneg_right (hBase.trans hGmax) (by norm_num)).trans_lt hGret).trans_le hGup
  have hDen : D≤R*δ := native_bishop_mobius_nearmax_comparison_forces_scaled_denominator hc hC hu hδ hD hComp'
  have hU : u=e k*δ*(1+p k) := by dsimp [u,δ]; ring
  have hGcap : G k b≤C*(e k*(1+p k)/δ) := by
    calc
      _≤C*u/D^2 := hGup
      _≤C*u/δ^2 := div_le_div_of_nonneg_left (mul_nonneg hC.le hu.le) (sq_pos_of_pos hδ)
        ((sq_le_sq₀ hδ.le hD.le).mpr hDδ)
      _=_ := by rw [hU]; field_simp [hδ.ne']
  have hGb : 0≤G k b := ((mul_nonneg hc.le (norm_nonneg _))).trans (hComp k b hb).1
  have hR' := (native_hofer_actual_radial_deficit_and_true_round_boundary_dist zero_lt_one b (S.center_inside n)).1
  have hDef : d=(1-‖Complex.equivRealProdCLM.symm b‖)*G k b := by
    unfold d nativeCayleyCenterDepth
    rw [S.scale_def,div_inv_eq_mul]
  have hRadBound : d≤2*(R*C)*e k := by
    rw [hDef]
    calc
      _≤D*G k b := mul_le_mul_of_nonneg_right hRad hGb
      _≤(R*δ)*(C*(e k*(1+p k)/δ)) := mul_le_mul hDen hGcap hGb (by positivity)
      _=R*C*(e k*(1+p k)*(δ/δ)) := by ring
      _=(R*C*e k)*(1+p k) := by rw [div_self hδ.ne',mul_one]; ring
      _≤(R*C*e k)*2 := mul_le_mul_of_nonneg_left (by linarith only [hP])
        (mul_nonneg (mul_nonneg hR.le hC.le) (native_bishop_S3_shrinking_mobius_radius_pos k).le)
      _=_ := by ring
  have hd : 0<d := (native_Cayley_original_center_factors zero_lt_one (S.scale_pos n) b (S.center_inside n)).1
  refine ⟨hd,hRadBound,?_⟩
  exact (div_le_div_of_nonneg_right hR' (S.scale_pos n).le).trans hRadBound

#print axioms native_bishop_S3_mobius_original_denominator_bounds
#print axioms native_bishop_S3_mobius_original_boundary_ray_multiplier_exact
#print axioms actual_native_bishop_S3_mobius_original_boundary_gradient_diverges
#print axioms actual_native_bishop_S3_mobius_true_unweighted_nearmax_selection_exists
#print axioms actual_native_bishop_S3_mobius_every_true_nearmax_original_depth_vanishes
end CannasHarness.Smooth.Ch11HoferNativeBubble

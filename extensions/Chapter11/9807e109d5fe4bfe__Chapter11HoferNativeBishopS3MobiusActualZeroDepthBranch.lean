import CannasHarness.Chapter11HoferNativeBishopS3MobiusTrueNearMaximumDepth
import CannasHarness.Chapter11HoferNativeBishopActualZeroDepthSingularLayer

/-! The concrete family reaches the genuinely extracted zero-depth
characteristic-singular branch of the resident unweighted selection
interface. This verifies a reparametrization effect in precisely
that interface, not a claim about a parametrically normalized
Bishop family or the closed-Reeb theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1700000
noncomputable section
open Set Filter Function Metric Topology Manifold Bundle
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "S3" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "F₀" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "K" => nativeHoferRoundClosedDisk 1
local notation "ι" => nativeHoferS3PlaneProjection
local notation "j" => (Subtype.val : S3→E₄)
local notation "U" => nativeHoferS3PlaneAmbient
local notation "G" => nativeBishopS3MobiusOriginalGradient

theorem actual_native_S3_mobius_selected_both_actual_depths_tend_to_zero
    (S : NativeHoferUnweightedDiskSelection 1 G) :
      Tendsto (fun n=>nativeCayleyCenterDepth 1 (S.scale n) (S.center n)) atTop (𝓝 0) ∧
      Tendsto S.scaledDistance atTop (𝓝 0) := by
  obtain ⟨M,_,hM⟩ := actual_native_bishop_S3_mobius_every_true_nearmax_original_depth_vanishes S
  have hTail : Tendsto (fun n : ℕ=>n+S.tail) atTop atTop :=
    tendsto_atTop_mono (fun n=>Nat.le_add_right n _) tendsto_id
  have hZero : Tendsto (fun n=>M*e (n+S.tail)) atTop (𝓝 (0:ℝ)) := by
    have hE : Tendsto (fun n=>e (n+S.tail)) atTop (𝓝 (0:ℝ)) :=
      (native_bishop_S3_shrinking_mobius_parameters_tend.1).comp hTail
    simpa only [mul_zero] using hE.const_mul M
  refine ⟨squeeze_zero (fun n=>(hM n).1.le) (fun n=>(hM n).2.1) hZero,?_⟩
  exact squeeze_zero (fun n=>div_nonneg infDist_nonneg (S.scale_pos n).le)
    (fun n=>(hM n).2.2) hZero

theorem actual_native_S3_mobius_every_same_extracted_closed_left_limit_constant
    (S : NativeHoferUnweightedDiskSelection 1 G) {σ : ℕ→ℕ}
    (L : NativeBishopActualBoundedDepthCayleyC0 F₀ j 0 S σ) :
    (∀ y∈nativeBishopClosedCayleyLeft,L.g y=(0,U 0) ∧ L.v y=ι 0) ∧
    (∀ n,L.actualMovingOriginalCayleyPoint n∈nativeHoferCROpenLeft ∧
      (1/16:ℝ)≤‖fderiv ℝ (L.actualMovingOriginalCayleyObservation n) (L.actualMovingOriginalCayleyPoint n)‖) := by
  let F := nativeBishopStandardS3ConcreteShrinkingMobiusFamily
  let k := fun n=>σ (L.τ n)
  let I := fun n=>k n+S.tail
  let T := fun n=>nativeBishopSelectedDiskChart S.center S.scale 1 (k n)
  have hI : Tendsto I atTop atTop := L.strict_actual.tendsto_atTop
  obtain ⟨hj,hEmb,_⟩ := native_bishop_standard_S3_ambient_observation_is_smooth_embedding
  constructor
  · intro y hy
    have hY (n : ℕ) : T n y∈K :=
      actual_native_bishop_Cayley_closed_left_maps_true_disk zero_lt_one (S.scale (k n))
        (S.scale_pos (k n)) (S.center (k n)) hy
    let q := fun n=>(F.height (I n) (T n y),(F.projection (I n) (T n y)).val)
    have hL := (L.value_tend ‖y‖).tendsto_at
      (show y∈closedBall (0:P) ‖y‖∩nativeBishopClosedCayleyLeft from
        ⟨mem_closedBall_zero_iff.mpr le_rfl,hy⟩)
    have hL' : Tendsto q atTop (𝓝 (L.g y)) := by
      refine hL.congr (fun n=>?_ )
      change (F.height (I n) (T n y)-(F.boundaryHeight (I n)-0),
        (F.projection (I n) (T n y)).val)=q n
      have hS : F.boundaryHeight (I n)=0 := rfl
      rw [hS,sub_zero,sub_zero]
    have hC : Tendsto q atTop (𝓝 ((0:ℝ),U (0:P))) := by
      apply Metric.tendsto_nhds.mpr
      intro η hη
      filter_upwards [hI.eventually ((Metric.tendstoUniformlyOn_iff.mp
        native_bishop_S3_concrete_mobius_actual_observations_uniformly_collapse) η hη)] with n hn
      exact (dist_comm _ _).trans_lt (hn (T n y) (hY n))
    have hG := tendsto_nhds_unique hL' hC
    refine ⟨hG,hEmb.injective ?_⟩
    rw [L.common_original_projection y,hG]
    rfl
  · exact fun n=>L.actual_unscaled_moving_center_observation_jet_lower zero_lt_one hj n

theorem actual_native_bishop_S3_mobius_has_extracted_zero_depth_characteristic_singular_branch :
    ∃ S : NativeHoferUnweightedDiskSelection 1 G,
      ∃ L : NativeBishopActualBoundedDepthCayleyC0 F₀ j 0 S id,
        L.d=0 ∧ (0:P)∈K ∧ L.v 0=ι 0 ∧
        (∀ v : P,Form.eval₁ actualWeinsteinStandardAlphaS3 (ι 0) (mfderiv IP IS ι 0 v)=0) ∧
        (∀ z∈nativeBishopClosedCayleyLeft,L.g z=(0,U 0) ∧ L.v z=ι 0) ∧
        (∀ n,L.actualMovingOriginalCayleyPoint n∈nativeHoferCROpenLeft ∧
          (1/16:ℝ)≤‖fderiv ℝ (L.actualMovingOriginalCayleyObservation n) (L.actualMovingOriginalCayleyPoint n)‖) := by
  obtain ⟨S⟩ := actual_native_bishop_S3_mobius_true_unweighted_nearmax_selection_exists
  obtain ⟨hD,hV⟩ := actual_native_S3_mobius_selected_both_actual_depths_tend_to_zero S
  obtain ⟨hj,hEmb,_⟩ := native_bishop_standard_S3_ambient_observation_is_smooth_embedding
  have hNear : ¬ Tendsto (fun n=>S.scaledDistance (id n)) atTop atTop := by
    intro hBad
    have hFalse : ∀ᶠ n : ℕ in atTop,False := by
      filter_upwards [hBad.eventually (eventually_ge_atTop (1:ℝ)),hV.eventually (Iio_mem_nhds zero_lt_one)]
        with n hN hM
      exact (not_le_of_gt hM) hN
    exact hFalse.exists.choose_spec
  obtain ⟨L⟩ := actual_native_bishop_bounded_depth_closed_cayley_native_C0 F₀ zero_lt_one j hj hEmb 0
    (native_hofer_round_closed_disk_isCompact zero_le_one)
    native_hofer_S3_plane_projection_smooth.continuous.continuousOn S id strictMono_id hNear
  have hD' : Tendsto (fun n=>nativeCayleyCenterDepth 1 (S.scale (id (L.τ n))) (S.center (id (L.τ n))))
      atTop (𝓝 0) := hD.comp L.strict_refine.tendsto_atTop
  have hd : L.d=0 := tendsto_nhds_unique L.depth_tend hD'
  obtain ⟨hC,hJet⟩ := actual_native_S3_mobius_every_same_extracted_closed_left_limit_constant S L
  have hSeam : (0:P)∈nativeBishopClosedCayleyLeft := by
    change (0:ℝ)≤0
    exact le_rfl
  refine ⟨S,L,hd,?_,(hC 0 hSeam).2,native_bishop_standard_S3_affine_filling_origin_actual_characteristic,hC,hJet⟩
  norm_num [nativeHoferRoundClosedDisk,nativeHoferRadiusSq]

#print axioms actual_native_S3_mobius_selected_both_actual_depths_tend_to_zero
#print axioms actual_native_S3_mobius_every_same_extracted_closed_left_limit_constant
#print axioms actual_native_bishop_S3_mobius_has_extracted_zero_depth_characteristic_singular_branch
end CannasHarness.Smooth.Ch11HoferNativeBubble

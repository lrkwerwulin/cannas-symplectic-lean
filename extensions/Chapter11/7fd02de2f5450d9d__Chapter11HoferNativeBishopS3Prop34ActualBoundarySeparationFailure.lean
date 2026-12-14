import CannasHarness.Chapter11HoferNativeBishopS3AffineActualCharacteristicLeaves
import CannasHarness.Chapter11HoferNativeBishopS3MobiusSameTrueDiskEnergy
import CannasHarness.Chapter11HoferNativeBishopS3MarkedActualRadialSpeed

/-! The locally collapsing sphere rows fail the uniform separation
requirement of Proposition 34. Their fixed affine filling is also
not the Legendrian-boundary disk assumed there. The scope is exactly
the explicit existing standard sphere family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function Complex Manifold MeasureTheory Metric
open scoped ContDiff Manifold ENNReal Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "S" => NativeWeinsteinS3
local notation "IP" => 𝓘(ℝ,P)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "B" => nativeHoferS3PlaneB

theorem native_bishop_S3_actual_boundary_uniformly_loses_any_continuous_center_gap
    (g : S→ℝ) (hg : ContinuousAt g (ι (0:P))) (h0 : g (ι (0:P))=0)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ z∈nativeRoundBoundary 1,|g ((F).projection n z)|<ε := by
  have hI : ContinuousAt ι (0:P) := native_hofer_S3_plane_projection_smooth.continuous.continuousAt
  have hCo : ContinuousAt (g∘ι) (0:P) := hg.comp hI
  obtain ⟨δ,hδ,hNear⟩ := Metric.continuousAt_iff.mp hCo ε hε
  filter_upwards [native_bishop_S3_shrinking_mobius_parameters_tend.1.eventually (Iio_mem_nhds hδ)] with n hn
  intro z hz
  have hK : z∈nativeHoferRoundClosedDisk 1 := (show nativeHoferRadiusSq z=(1:ℝ)^2 from hz).le
  have hw : dist ((F).filling n z) 0<δ := by
    rw [dist_zero_right]
    exact (native_bishop_S3_concrete_mobius_filling_norm_cap n hK).trans_lt hn
  have hh := hNear hw
  change dist (g (ι ((F).filling n z))) (g (ι (0:P)))<ε at hh
  rw [h0,Real.dist_eq,sub_zero] at hh
  exact hh

theorem native_bishop_S3_actual_row_boundaries_do_not_stay_away_from_any_set_containing_singular_origin
    (sing : Set S) (hsing : ι (0:P)∈sing) :
    ¬ ∃ ε>0,∀ (n : ℕ) z,z∈nativeRoundBoundary 1→ ε≤Metric.infDist ((F).projection n z) sing := by
  rintro ⟨ε,hε,ha⟩
  let g := fun y : S=>dist y (ι (0:P))
  have hg : ContinuousAt g (ι (0:P)) := (continuous_id.dist continuous_const).continuousAt
  have h0 : g (ι (0:P))=0 := dist_self _
  obtain ⟨n,hN⟩ := (native_bishop_S3_actual_boundary_uniformly_loses_any_continuous_center_gap g hg h0 hε).exists
  have hz : domainS∈nativeRoundBoundary 1 := by
    change nativeHoferRadiusSq domainS=(1:ℝ)^2
    norm_num [nativeHoferRadiusSq,domainS]
  have hDist : dist ((F).projection n domainS) (ι (0:P))<ε :=
    (le_abs_self _).trans_lt (hN _ hz)
  have hI : Metric.infDist ((F).projection n domainS) sing≤
      dist ((F).projection n domainS) (ι (0:P)) := Metric.infDist_le_dist_of_mem hsing
  exact (not_le_of_gt hDist) ((ha n _ hz).trans hI)

theorem native_bishop_S3_radial_normalization_does_not_restore_uniform_singular_separation
    (sing : Set S) (hsing : ι (0:P)∈sing) :
    ¬ ∃ ε>0,∀ (n : ℕ) z,z∈nativeRoundBoundary 1→ ε≤Metric.infDist ((G).projection n z) sing := by
  rintro ⟨ε,hε,hG⟩
  apply native_bishop_S3_actual_row_boundaries_do_not_stay_away_from_any_set_containing_singular_origin sing hsing
  refine ⟨ε,hε,fun n z hz=>?_⟩
  let f := fun x : P=>((F).height n x,(F).projection n x)
  let g := fun x : P=>((G).height n x,(G).projection n x)
  have he : (f '' nativeRoundBoundary 1)=(g '' nativeRoundBoundary 1) :=
    (native_bishop_S3_actual_unparametrized_lifted_open_closed_and_boundary_images_unchanged n).2.2
  have hz' : f z∈g '' nativeRoundBoundary 1 := he ▸ mem_image_of_mem f hz
  obtain ⟨w,hw,hh⟩ := hz'
  have hP : (G).projection n w=(F).projection n z := congrArg Prod.snd hh
  rw [←hP]
  exact hG n w hw

theorem native_bishop_S3_actual_affine_round_contact_coefficient (r t : ℝ) :
    let z := nativeHoferCircle r t
    let v := nativeHoferCircleVelocity r t
    Form.eval₁ α (ι z) (mfderiv IP IS ι z v)=Real.pi*r^2/(1+r^2) := by
  let z := nativeHoferCircle r t
  have hR : z.1^2+z.2^2=r^2 := native_hofer_circle_radius_sq r t
  refine (native_bishop_S3_affine_true_contact_covector_all_vectors z (nativeHoferCircleVelocity r t)).trans ?_
  change (z.1*(nativeHoferTurn*z.1)-z.2*(-(nativeHoferTurn*z.2)))/(2*(z.1^2+z.2^2+1))=_
  have hA : z.1*(nativeHoferTurn*z.1)-z.2*(-(nativeHoferTurn*z.2))=
    nativeHoferTurn*(z.1^2+z.2^2) := by ring
  rw [hA,hR,nativeHoferTurn]
  have hN : (1+r^2:ℝ)≠0 := by positivity
  have hN' : (r^2+1:ℝ)≠0 := by positivity
  field_simp [hN,hN']
  ring

theorem native_bishop_S3_actual_affine_outer_boundary_not_legendrian :
    ¬ ∀ t : ℝ,
      Form.eval₁ α (ι (nativeHoferCircle 1 t))
        (mfderiv IR IS (ι∘nativeHoferCircle 1) t (1:ℝ))=0 := by
  intro he
  have h := he 0
  rw [native_hofer_disk_boundary_actual_column ι isOpen_univ
    native_hofer_S3_plane_projection_smooth.contMDiffOn 1 0 (mem_univ _),
    native_bishop_S3_actual_affine_round_contact_coefficient] at h
  exact (by positivity : 0<Real.pi*(1:ℝ)^2/(1+(1:ℝ)^2)).ne' h

theorem native_bishop_S3_same_rows_actual_area_numeric_value (n : ℕ) :
    nativeBishopS3ActualFillingSignedArea (e n)=Real.pi*(e n)^2/(1+(e n)^2) := by
  let u := (G).projection n
  let q := e n
  have hU : u∘nativeHoferCircle 1=ι∘nativeHoferCircle q := by
    funext t
    change ι ((G).filling n (nativeHoferCircle 1 t))=ι (nativeHoferCircle q t)
    rw [native_bishop_S3_radial_rows_true_scalar_map]
    apply congrArg ι
    apply Prod.ext
    · change e n*(1*Real.cos (nativeHoferTurn*t-Real.pi))=q*Real.cos (nativeHoferTurn*t-Real.pi)
      rw [one_mul]
    · change e n*(1*Real.sin (nativeHoferTurn*t-Real.pi))=q*Real.sin (nativeHoferTurn*t-Real.pi)
      rw [one_mul]
  have hA := (native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area n).2
  rw [←hA]
  unfold nativeDiskSignedBoundaryAction
  calc
    _=∫ t in (0:ℝ)..1,Real.pi*q^2/(1+q^2) := by
      apply intervalIntegral.integral_congr
      intro t _
      change Form.eval₁ α ((u∘nativeHoferCircle 1) t)
        (mfderiv IR IS (u∘nativeHoferCircle 1) t (1:ℝ))=_
      rw [hU,native_hofer_disk_boundary_actual_column ι isOpen_univ
        native_hofer_S3_plane_projection_smooth.contMDiffOn q t (mem_univ _)]
      exact native_bishop_S3_actual_affine_round_contact_coefficient q t
    _=_ := by simp [q]

theorem native_bishop_S3_same_intrinsic_area_tends_to_zero :
    Tendsto (fun n=>nativeBishopS3ActualFillingSignedArea (e n)) atTop (𝓝 0) := by
  let a := fun x : ℝ=>Real.pi*x^2/(1+x^2)
  have ha₀ : a 0=0 := by simp [a]
  have hSq : Continuous (fun x : ℝ=>x^2) := continuous_id.pow 2
  have ha : ContinuousAt a (0:ℝ) :=
    ((continuous_const.mul hSq).continuousAt).div ((continuous_const.add hSq).continuousAt) (by simp)
  have h := ha.tendsto.comp native_bishop_S3_shrinking_mobius_parameters_tend.1
  change Tendsto (fun n=>a (e n)) atTop (𝓝 (a 0)) at h
  rw [ha₀] at h
  exact h.congr (fun n=>(native_bishop_S3_same_rows_actual_area_numeric_value n).symm)

#print axioms native_bishop_S3_actual_boundary_uniformly_loses_any_continuous_center_gap
#print axioms native_bishop_S3_actual_row_boundaries_do_not_stay_away_from_any_set_containing_singular_origin
#print axioms native_bishop_S3_actual_affine_round_contact_coefficient
#print axioms native_bishop_S3_actual_affine_outer_boundary_not_legendrian
#print axioms native_bishop_S3_same_rows_actual_area_numeric_value
#print axioms native_bishop_S3_radial_normalization_does_not_restore_uniform_singular_separation
#print axioms native_bishop_S3_same_intrinsic_area_tends_to_zero
end CannasHarness.Smooth.Ch11HoferNativeBubble

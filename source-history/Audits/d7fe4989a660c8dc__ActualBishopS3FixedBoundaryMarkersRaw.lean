import CannasHarness.Chapter11HoferNativeBishopS3MarkedActualRadialSpeed

/-! Literal cross-checks of the marker convention and observed quantities. -/
set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Complex Manifold Bundle
open scoped Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "CE" => Complex.equivRealProdCLM
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "q" => nativeBishopS3ShrinkingMobiusRadius

theorem raw_native_bishop_real_source_three_distinct_boundary_marks {p : ℝ} (hp : |p|<1)
    {x y z : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ((x-(p:ℂ))/(1-(p:ℂ)*x)=x ∧ (y-(p:ℂ))/(1-(p:ℂ)*y)=y ∧
      (z-(p:ℂ))/(1-(p:ℂ)*z)=z) ↔ p=0 :=
  native_bishop_real_mobius_three_fixed_markers_force_identity hp hx hy hz hxy hxz hyz

theorem raw_native_bishop_S3_radius_corrected_actual_boundary_marker {w : ℂ} (hw : ‖w‖=1)
    (n : ℕ) :
    (7/16:ℝ)*(‖w-1‖*‖w+1‖) ≤
      ‖((q n:ℝ):ℂ)⁻¹*((CE).symm ((F).filling n (CE w)))-w‖ :=
  native_bishop_S3_actual_normalized_mark_displacement_lower n hw

theorem raw_native_bishop_S3_actual_three_mark_fixture {x y z : ℂ}
    (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    ∃ w : ℂ, (w=x ∨ w=y ∨ w=z) ∧ CE w∈nativeRoundBoundary 1 ∧
      ∃ ε>0,∀ n : ℕ, ε≤‖((q n:ℝ):ℂ)⁻¹*((CE).symm ((F).filling n (CE w)))-w‖ ∧
        (F).projection n (CE w)≠nativeHoferS3PlaneProjection (CE (((q n:ℝ):ℂ)*w)) :=
  native_bishop_S3_actual_three_marks_uniformly_fail_fixed_radial_targets hx hy hz hxy hxz hyz

theorem raw_native_bishop_S3_boundary_normalizing_same_actual_point
    (n : ℕ) {w : ℂ} (hw : ‖w‖=1) :
    let p := nativeBishopS3EscapingMobiusParameter n
    let z := CE ((w+(p:ℂ))/(1+(p:ℂ)*w))
    z∈nativeRoundBoundary 1 ∧
      (F).projection n z=nativeHoferS3PlaneProjection (CE (((q n:ℝ):ℂ)*w)) := by
  have h : nativeBishopS3ActualMobiusSourceUndo n (CE w)=
      CE ((w+(nativeBishopS3EscapingMobiusParameter n:ℂ))/
        (1+(nativeBishopS3EscapingMobiusParameter n:ℂ)*w)) := by
    simp only [nativeBishopS3ActualMobiusSourceUndo,nativeBishopScaledDiskMobius,
      Complex.ofReal_one,one_mul,Complex.equivRealProdCLM.symm_apply_apply,
      nativeBishopUnitMobius,nativeCayleyDenom,Complex.ofReal_neg,sub_neg_eq_add,neg_mul]
  simpa only [h] using native_bishop_S3_actual_undo_preserves_true_radial_boundary_assignments n hw

theorem raw_native_bishop_S3_same_original_gradient_not_divergently_selectable_after_undo :
    Nonempty (NativeHoferUnweightedDiskSelection 1 nativeBishopS3MobiusOriginalGradient) ∧
      IsEmpty (NativeHoferUnweightedDiskSelection 1
        (fun n=>nativeBubbleGradientSize
          (nativeBishopAffineObservedSpeed (E:=E₃) (Subtype.val : NativeWeinsteinS3→E₄))
          ((G).projection n) ((G).height n))) :=
  native_bishop_S3_actual_unweighted_selection_contrast_under_radial_normalization

#print axioms raw_native_bishop_real_source_three_distinct_boundary_marks
#print axioms raw_native_bishop_S3_radius_corrected_actual_boundary_marker
#print axioms raw_native_bishop_S3_actual_three_mark_fixture
#print axioms raw_native_bishop_S3_boundary_normalizing_same_actual_point
#print axioms raw_native_bishop_S3_same_original_gradient_not_divergently_selectable_after_undo

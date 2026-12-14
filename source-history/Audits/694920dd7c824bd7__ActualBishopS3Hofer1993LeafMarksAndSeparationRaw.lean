import CannasHarness.Chapter11HoferNativeBishopS3OriginalThreeCharacteristicLeafMarks
import CannasHarness.Chapter11HoferNativeBishopS3Prop34ActualBoundarySeparationFailure

/-! Independent literal reading of the real contact covector, actual
regular one-leaf property, printed markers on geometric rays, and
source hypothesis failures on the same frozen example. -/
set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Manifold Complex Metric MeasureTheory
open scoped Manifold
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "C" => Complex.equivRealProdCLM
local notation "S" => NativeWeinsteinS3
local notation "ι" => nativeHoferS3PlaneProjection
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily

theorem raw_native_bishop_S3_literal_affine_contact_covector (z v : P) :
    Form.eval₁ α (ι z) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι z v)=
      (z.1*v.2-z.2*v.1)/(2*(z.1^2+z.2^2+1)) :=
  native_bishop_S3_affine_true_contact_covector_all_vectors z v

theorem raw_native_bishop_S3_actual_leaf_regular_points_same_positive_ray
    (γ : ℝ→P) {a b : ℝ} (hg : ∀ t∈Ioo a b,DifferentiableAt ℝ γ t)
    (h0 : ∀ t∈Ioo a b,γ t≠0)
    (hc : ∀ t∈Ioo a b,Form.eval₁ α (ι (γ t)) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι (γ t) (deriv γ t))=0)
    {x y : ℝ} (hx : x∈Ioo a b) (hy : y∈Ioo a b) :
    ∃ s : ℝ,0<s ∧ γ y=s • γ x :=
  (native_bishop_S3_actual_regular_characteristic_path_stays_on_single_positive_ray γ hg h0 hc hx hy).2

theorem raw_native_bishop_S3_Hofer76_actual_ray_inclusions_are_not_target_point_assumptions
    {p a : ℝ} (hp : |p|<1) (ha : 0<a) (h₁ : a<1) :
    let u := ι∘nativeBishopScaledDiskMobius p a
    let L := fun w : ℂ=>(fun r : ℝ=>ι (C ((r:ℂ)*w))) '' Ioo (0:ℝ) 1
    ((u (C (1:ℂ))∈L (1:ℂ)) ∧ (u (C I)∈L I) ∧ (u (C (-1:ℂ))∈L (-1:ℂ))) ↔ p=0 :=
  native_bishop_S3_Hofer76_true_characteristic_leaf_assignments_iff_parameter_zero hp ha h₁

theorem raw_native_bishop_S3_failure_of_fixed_separation_from_actual_characteristic_point
    (sing : Set S) (hsing : ι (0:P)∈sing) :
    ¬ ∃ ε>0,∀ (n : ℕ) z,z∈nativeRoundBoundary 1→ ε≤Metric.infDist ((F).projection n z) sing :=
  native_bishop_S3_actual_row_boundaries_do_not_stay_away_from_any_set_containing_singular_origin sing hsing

theorem raw_native_bishop_S3_exact_source_lemma35_model_area (n : ℕ) :
    let q := nativeBishopS3ShrinkingMobiusRadius n
    (∫ w in nativeHoferRoundDisk q,Form.eval₂ (Form.exteriorDerivative α) (ι w)
      (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainS) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainT) ∂volume)=
      Real.pi*q^2/(1+q^2) :=
  native_bishop_S3_same_rows_actual_area_numeric_value n

#print axioms raw_native_bishop_S3_literal_affine_contact_covector
#print axioms raw_native_bishop_S3_actual_leaf_regular_points_same_positive_ray
#print axioms raw_native_bishop_S3_Hofer76_actual_ray_inclusions_are_not_target_point_assumptions
#print axioms raw_native_bishop_S3_failure_of_fixed_separation_from_actual_characteristic_point
#print axioms raw_native_bishop_S3_exact_source_lemma35_model_area
end

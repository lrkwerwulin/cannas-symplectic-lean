import CannasHarness.Chapter11HoferNativeBishopS3MobiusSameTrueDiskEnergy

/-! Literal checks of the Cayley denominator, the source and target
Borel action measures, and the exact real common filling integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Complex Manifold MeasureTheory
open scoped Manifold ENNReal
open CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11ActualStandardS3Radial Ch11HoferNativeStandardS3 Ch11HoferNativeSphereTangentLift
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "F" => nativeBishopStandardS3ConcreteShrinkingMobiusFamily
local notation "G" => nativeBishopS3ActualZeroParameterRadialRows
local notation "α" => actualWeinsteinStandardAlphaS3
local notation "e" => nativeBishopS3ShrinkingMobiusRadius
local notation "D" => nativeHoferRoundDisk 1
local notation "ι" => nativeHoferS3PlaneProjection
local notation "mu" => nativeHoferOriginalFixedAngleCircleMeasure α

theorem raw_native_bishop_real_mobius_literal_positive_Cayley_reparametrization
    {p : ℝ} (hp : |p|<1) (t : ℝ) :
    let k := (1+p)/(1-p)
    nativeBishopUnitMobius p ((1+(t:ℂ)*I)/(1-(t:ℂ)*I))=
      (1+(((k*t:ℝ):ℂ)*I))/(1-(((k*t:ℝ):ℂ)*I)) := by
  simpa only [nativeUnitCayley,nativeCayleyDenom,Complex.ofReal_one,one_mul,
    nativeBishopRealMobiusPositiveCayleyScale] using native_bishop_unit_mobius_exact_real_axis_cayley hp t

theorem raw_native_bishop_S3_source_action_true_mobius_Borel_pushforward (n : ℕ) :
    Measure.map (nativeBishopScaledDiskMobius (1-(e n)^3) 1) (mu ((F).projection n) 1)
      =mu ((G).projection n) 1 :=
  native_bishop_S3_actual_fixed_angle_boundary_action_pushforward n

theorem raw_native_bishop_S3_same_actual_target_boundary_measure (n : ℕ) :
    Measure.map ((F).projection n) (mu ((F).projection n) 1)=
      Measure.map ((G).projection n) (mu ((G).projection n) 1) :=
  native_bishop_S3_actual_same_target_contact_measure n

theorem raw_native_bishop_S3_same_oriented_area_for_both_signed_actions (n : ℕ) :
    let A := ∫ w in nativeHoferRoundDisk (e n),Form.eval₂ (Form.exteriorDerivative α) (ι w)
      (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainS) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainT) ∂volume
    nativeDiskSignedBoundaryAction α ((F).projection n) 1=A ∧
      nativeDiskSignedBoundaryAction α ((G).projection n) 1=A :=
  native_bishop_S3_both_actual_rows_signed_action_equal_true_filling_area n

theorem raw_native_bishop_S3_true_same_every_cutoff_at_the_original_fixed_height
    (n : ℕ) (c : AdmissibleHoferCutoff) :
    let A := ∫ w in nativeHoferRoundDisk (e n),Form.eval₂ (Form.exteriorDerivative α) (ι w)
      (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainS) (mfderiv 𝓘(ℝ,P) 𝓘(ℝ,E₃) ι w domainT) ∂volume
    actualOpenDomainHoferEnergy α ((F).projection n) ((F).height n) D=ENNReal.ofReal A ∧
    actualOpenDomainHoferEnergy α ((G).projection n) ((G).height n) D=ENNReal.ofReal A ∧
    (∫⁻ w in D,ENNReal.ofReal (actualHoferDensity α ((F).projection n) ((F).height n) c.toFun w) ∂volume)=
      ENNReal.ofReal (c.toFun 0*A) ∧
    (∫⁻ w in D,ENNReal.ofReal (actualHoferDensity α ((G).projection n) ((G).height n) c.toFun w) ∂volume)=
      ENNReal.ofReal (c.toFun 0*A) := by
  have h := native_bishop_S3_both_actual_rows_same_true_disk_energy_and_all_cutoffs n
  exact ⟨h.2.1,h.2.2.1,h.2.2.2 c⟩

#print axioms raw_native_bishop_real_mobius_literal_positive_Cayley_reparametrization
#print axioms raw_native_bishop_S3_source_action_true_mobius_Borel_pushforward
#print axioms raw_native_bishop_S3_same_actual_target_boundary_measure
#print axioms raw_native_bishop_S3_same_oriented_area_for_both_signed_actions
#print axioms raw_native_bishop_S3_true_same_every_cutoff_at_the_original_fixed_height

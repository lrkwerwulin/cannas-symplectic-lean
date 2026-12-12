import CannasHarness.Chapter11HoferNativeStandardS3AffineEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Audit
open Ch11ActualStandardS3Radial Ch11HoferEnergy Ch11HoferNativeStandardS3

/-- The old exact standard form is contact independently of the
plane. The witness uses normalized Reeb, not a reparameterized
comparison with a different form. -/
theorem original_alpha_is_contact_raw : Form.IsContactForm actualWeinsteinStandardAlphaS3 := by
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := actual_weinstein_S3_conformal_contact_type
    (fun _=>1) contMDiff_const (fun _=>zero_lt_one)
  simpa only [one_smul] using hc

theorem literal_standard_sphere_finite_energy_plane_raw :
    ∃ G : NativeWholePlaneCRMap actualWeinsteinStandardAlphaS3 nativeHoferStandardS3Reeb
      (fun p v=>nativeHoferStandardS3J p v),
      (∀ x y : ℝ,
        let b := x^2+y^2+1
        let scale := (Real.sqrt b)⁻¹
        (G.u (x,y)).val 0=scale*x ∧
        (G.u (x,y)).val 1=scale*y ∧
        (G.u (x,y)).val 2=scale ∧
        (G.u (x,y)).val 3=0 ∧
        G.a (x,y)=(1/4:ℝ)*Real.log b) ∧
      (∃ q₁ q₂ : ℝ×ℝ,(G.a q₁,G.u q₁)≠(G.a q₂,G.u q₂)) ∧
      IsReebVectorField actualWeinsteinStandardAlphaS3 nativeHoferStandardS3Reeb ∧
      actualOpenDomainHoferEnergy actualWeinsteinStandardAlphaS3 G.u G.a (univ:Set (ℝ×ℝ))=
        ENNReal.ofReal Real.pi ∧
      actualOpenDomainHoferEnergy actualWeinsteinStandardAlphaS3 G.u G.a (univ:Set (ℝ×ℝ))<(∞:ℝ≥0∞) := by
  refine ⟨nativeHoferStandardS3AffineCRPlane,?_,native_hofer_S3_affine_plane_nonconstant,
    native_hofer_S3_standard_is_normalized_Reeb,native_hofer_S3_affine_energy_eq_pi,
    native_hofer_S3_affine_energy_finite⟩
  intro x y
  obtain ⟨h0,h1,h2,h3⟩ := native_hofer_S3_plane_ambient_coordinates (x,y)
  exact ⟨h0,h1,h2,h3,rfl⟩

theorem standard_affine_weighted_all_cutoffs_original_scale_raw (c : AdmissibleHoferCutoff) (s : ℝ) :
    let r := Real.exp ((2*Real.pi)*s)
    nativeCutoffEndFlux actualWeinsteinStandardAlphaS3 nativeHoferS3LogProjection
      nativeHoferS3LogHeight c.toFun s =
      c.toFun ((1/4:ℝ)*Real.log (r^2+1))*(Real.pi*(r^2/(r^2+1))) := by
  rw [native_hofer_S3_log_weighted_flux,native_hofer_S3_log_height_eval]
  rfl

#print axioms original_alpha_is_contact_raw
#print axioms literal_standard_sphere_finite_energy_plane_raw
#print axioms standard_affine_weighted_all_cutoffs_original_scale_raw
end CannasHarness.Smooth.Audit

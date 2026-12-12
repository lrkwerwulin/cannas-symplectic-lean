import CannasHarness.Chapter11ActualAmbientCharacteristicLift

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch11ActualStandardS3Radial Ch11ActualRadialLiouville Ch11ActualPositiveSphereRadialGraph
open Ch11ActualAmbientCharacteristicLift
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => 𝓘(ℝ,E₃)
local notation "IA" => 𝓘(ℝ,E₄)
theorem ActualAmbientRadialCharacteristicReebRaw
    (r : NativeWeinsteinS3→ℝ) (hr : ContMDiff IS IR ∞ r) (hp : ∀p,0<r p)
    (R : SmoothVectorField E₃ NativeWeinsteinS3)
    (hR : IsReebVectorField (Form.pullback (E:=E₃) (fun p : NativeWeinsteinS3=>r p • p.val)
      (actualWeinsteinLiouville actualWeinsteinOmegaR4)) R)
    (Γ : ℝ→E₄) (hΓ : ContDiff ℝ ∞ Γ)
    {T : ℝ} (hT : 0<T) (hP : Periodic Γ T)
    (hImage : ∀t,Γ t∈range (fun p : NativeWeinsteinS3=>r p • p.val))
    (hReg : ∀t,deriv Γ t≠0)
    (hC : ∀ (t : ℝ) (p : NativeWeinsteinS3),r p • p.val=Γ t →
      ∀ u : E₃,actualWeinsteinOmegaR4 ![deriv Γ t,
        mfderiv IS IA (fun p : NativeWeinsteinS3=>r p • p.val) p u]=0) :
    ∃ (P : ℝ) (η : ℝ→NativeWeinsteinS3),0<P ∧ ContMDiff IR IS ∞ η ∧
      range (fun t=>r (η t) • (η t).val)=range Γ ∧
      r (η 0) • (η 0).val=Γ 0 ∧ Periodic η P ∧
      ∀ t,mfderiv IR IS η t (1:ℝ)=R.atPoint (η t) :=
  actual_ambient_radial_closed_characteristic_to_S3_reeb r hr hp R hR Γ hΓ hT hP hImage hReg hC
#print axioms ActualAmbientRadialCharacteristicReebRaw
end CannasHarness.Smooth


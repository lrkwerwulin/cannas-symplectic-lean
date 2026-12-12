import CannasHarness.Chapter10ActualSpacetimeContactPfaff

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric ContinuousAlternatingMap
open scoped ContDiff Manifold
namespace CannasHarness.Smooth
open Ch10ActualNativePfaffPencil Ch10ActualNativePfaffField Ch10ActualSpacetimeContactPfaff
open Ch30ActualCircleCoupling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "F" => (E×ℝ)
local notation "G" => (F×ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
theorem ActualSpacetimeContactPfaffRaw (a b : E→A₁) {U : Set E} (hU : IsOpen U)
  (h0 : (0:E)∈U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
  (hz₀ : a 0=0) (hz₁ : b 0=0) (he : extDeriv a 0=extDeriv b 0)
  (hN : actualNativeLeftNondegenerate (extDeriv a 0)) :
  IsOpen (contactPfaffDomain a b U) ∧
  ContDiffOn ℝ ∞ (actualContactPfaffField a b) (contactPfaffDomain a b U) ∧
  (∀ t : ℝ, ((0:F),t)∈contactPfaffDomain a b U ∧ actualContactPfaffField a b ((0:F),t)=0) ∧
  (∀ q∈contactPfaffDomain a b U, actualContactSpacetimePfaff a b q
    ![(actualContactPfaffField a b q,1)]=0 ∧
      ∀ v : G, extDeriv (actualContactSpacetimePfaff a b) q ![(actualContactPfaffField a b q,1),v]=0) :=
  ⟨actual_contact_pfaff_domain_open a b hU ha hb,
  actual_contact_pfaff_field_smooth a b hU ha hb,
  fun t=>⟨actual_contact_pfaff_domain_center a b hU h0 ha hb he hN t,
    actual_contact_field_fixed_center a b hz₀ hz₁ t⟩,
  fun q hq=>⟨actual_contact_pfaff_null_on_suspension a b q,
    actual_contact_exterior_null_on_suspension a b hU ha hb hq⟩⟩
#print axioms ActualSpacetimeContactPfaffRaw
end CannasHarness.Smooth


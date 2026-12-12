import CannasHarness.Chapter10ActualSpacetimeContactPfaff
import CannasHarness.Chapter10ActualProtectedPfaffTransport

/-! True time-one local strict comparison of the native contact
Pfaff models, proved by the actual protected suspension of the
signed contraction field. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Manifold Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualStrictLocalContactComparison
open Ch10ActualNativePfaffPencil Ch10ActualNativePfaffField Ch10ActualSpacetimeContactPfaff
open Ch10ActualProtectedLocalSuspension Ch10ActualProtectedLocalEndpoint Ch10ActualProtectedPfaffTransport
open Ch30ActualCircleCoupling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "F" => (E×ℝ)
local notation "G" => (F×ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)

theorem exists_actual_strict_local_contact_comparison (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (h0 : (0:E)∈U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (ha₀ : a 0=0) (hb₀ : b 0=0)
    (hSame : extDeriv a 0=extDeriv b 0)
    (hN : actualNativeLeftNondegenerate (extDeriv a 0)) :
    ∃ e : OpenPartialHomeomorph F F,
      0∈e.source ∧ e 0=0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x∈e.source,∀ v : F,
        b (e x).1 ![(fderiv ℝ e x v).1]+(fderiv ℝ e x v).2=a x.1 ![v.1]+v.2 := by
  let W := contactPfaffDomain a b U
  let X := actualContactPfaffField a b
  let Θ := actualContactSpacetimePfaff a b
  let α := actualContactSpatialPfaff a b
  have hW : IsOpen W := actual_contact_pfaff_domain_open a b hU ha hb
  have hX : ContDiffOn ℝ ∞ X W := actual_contact_pfaff_field_smooth a b hU ha hb
  have hC : ({0}:Set F)×ˢtimeInterval⊆W := by
    rintro ⟨x,t⟩ ⟨hx,_⟩
    have h : x=0 := mem_singleton_iff.mp hx
    subst x
    exact actual_contact_pfaff_domain_center a b hU h0 ha hb hSame hN t
  obtain ⟨P⟩ := exists_actual_protected_model_motion X hW hX hC
    (fun t _=>actual_contact_field_fixed_center a b ha₀ hb₀ t)
  have hΘ : ContDiffOn ℝ ∞ Θ W :=
    (actual_contact_spacetime_pfaff_smooth a b ha hb).mono (fun _ h=>h.1)
  have hf := actual_protected_native_pfaff_transport P Θ hΘ α
    (fun q _ v=>actual_contact_spacetime_pfaff_eval a b q v)
    (fun q _=>actual_contact_pfaff_null_on_suspension a b q)
    (fun q hq v=>actual_contact_exterior_null_on_suspension a b hU ha hb hq v)
  obtain ⟨e,he₀,he0,hs,he,heF,heI,_⟩ := exists_actual_protected_endpoint P
  refine ⟨e,he₀,he0,heF,heI,?_⟩
  intro x hx v
  have h := hf x (hs hx) v
  rw [←he] at h
  change actualContactSpatialPfaff a b 1 (e x) ![fderiv ℝ e x v]=
    actualContactSpatialPfaff a b 0 x ![v] at h
  simpa only [actual_contact_spatial_pfaff_eval,contact_plaque_interpolate_one,
    contact_plaque_interpolate_zero] using h

#print axioms exists_actual_strict_local_contact_comparison
end CannasHarness.Smooth.Ch10ActualStrictLocalContactComparison


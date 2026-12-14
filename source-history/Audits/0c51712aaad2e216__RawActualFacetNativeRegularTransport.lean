import CannasHarness.Chapter29ActualFacetRegularSliceForm

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff
namespace RawActualFacetNativeRegularTransport
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetRegularChartTransport
open CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualFacetRegularSliceForm

variable {K I J : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (B : ActualPrimitiveFacetPresentation K J P)

local instance rawFacetTargetNorm (D : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget D) := inferInstance

local instance rawFacetTargetSpace (D : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget D) := inferInstance

theorem raw_original_signed_fderiv (z u : ↥A.indices → ℂ) (a : facetNormalKernel A) :
    fderiv ℝ (facetRestrictedMoment A) z u a =
      -(∑ i, a.val i * ((z i).re * (u i).re + (z i).im * (u i).im)) := by
  rw [facetRestrictedMoment_fderiv,facetRestrictedMomentJet_value]

variable (e : ↥A.indices ≃ ↥B.indices)
  (he : ∀ i, actualPrimitiveFacetNormalBound A i = actualPrimitiveFacetNormalBound B (e i))

theorem raw_true_regular_point_transport (z : facetLevel A) :
    Surjective (fderiv ℝ (facetRestrictedMoment A) z.val) ↔
      Surjective (fderiv ℝ (facetRestrictedMoment B) (facetLevelHomeomorph A B e he z).val) :=
  facetRestrictedMoment_onto_relabel_iff A B e he z.val

theorem raw_zero_level_kernel_action_jet
    (g : (facetPhaseNormal A).ker) (z : facetLevel A) (v : facetLevelTangentKernel A z.val) :
    (facetLevelTangentRelabel A B e he (facetLevelRotation A g.val z).val
      (facetKernelPhaseTangent A g z v)).val =
    (facetKernelPhaseTangent B (facetKernelMulEquiv A B e he g) (facetLevelHomeomorph A B e he z)
      (facetLevelTangentRelabel A B e he z.val v)).val :=
  facetKernelPhaseTangent_relabel A B e he g z v

theorem raw_actual_phase_preserves_restricted_book_tensor
    (g : (facetPhaseNormal A).ker) (z : facetLevel A) (u v : facetLevelTangentKernel A z.val) :
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A (facetKernelPhaseTangent A g z u).val
      (facetKernelPhaseTangent A g z v).val =
    (2 * Real.pi)⁻¹ * facetAmbientStandardTensor A u.val v.val :=
  facetKernelPhaseTangent_book_tensor A g z u v

variable {z : facetLevel A} (C : FacetRegularChart A z)
local notation "CB" => facetRelabelRegularChart A B e he z C
local notation "T" => facetLevelTangentRelabel A B e he z.val

theorem raw_new_normal_chart_moment_coordinate (x : ↥B.indices → ℂ) :
    ((CB).coordinates x).1 = facetRestrictedMoment B x :=
  (CB).moment_coordinate x

theorem raw_native_inverse_slice_jet :
    HasFDerivAt (fun u ↦ (CB).coordinates.symm (0,u))
      (facetLevelTangentKernel B (facetLevelHomeomorph A B e he z).val).subtypeL 0 :=
  (CB).inverse_slice_jet

theorem raw_allowed_slice_pullback_book_tensor
    (u v w : facetLevelTangentKernel A z.val) (hu : u ∈ facetRegularSliceDomain A C) :
    facetRegularSliceBookTensor B CB (T u) (T v) (T w) =
      facetRegularSliceBookTensor A C u v w :=
  facetRegularSliceBookTensor_relabel A B C e he u v w hu

theorem raw_if_actual_quotient_projection_jets
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : facetLevelTangentKernel A z.val) (hu : u ∈ facetRegularSliceDomain A C)
    (pA : facetLevelTangentKernel A z.val →L[ℝ] F)
    (pB : facetLevelTangentKernel B (facetLevelHomeomorph A B e he z).val →L[ℝ] G)
    (p : F →L[ℝ] G) (hP : pB.comp (T).toContinuousLinearMap = p.comp pA)
    (hOnto : Surjective pA) (ΓA : F → F → ℝ) (ΓB : G → G → ℝ)
    (hA : ∀ v w, ΓA (pA v) (pA w) = facetRegularSliceBookTensor A C u v w)
    (hB : ∀ v w, ΓB (pB v) (pB w) = facetRegularSliceBookTensor B CB (T u) v w) :
    ∀ a b, ΓB (p a) (p b) = ΓA a b :=
  facetDescendedTensor_from_compatible_onto_slice_jets A B C e he u hu pA pB p hP hOnto ΓA ΓB hA hB

#print axioms raw_original_signed_fderiv
#print axioms raw_true_regular_point_transport
#print axioms raw_zero_level_kernel_action_jet
#print axioms raw_actual_phase_preserves_restricted_book_tensor
#print axioms raw_new_normal_chart_moment_coordinate
#print axioms raw_native_inverse_slice_jet
#print axioms raw_allowed_slice_pullback_book_tensor
#print axioms raw_if_actual_quotient_projection_jets
end RawActualFacetNativeRegularTransport

import CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
import CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
open scoped BigOperators ContDiff Manifold
namespace RawActualFacetAuthorAmbientDilation
open CannasHarness.Smooth
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorAmbientSymplectic

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)
local notation "G" => (↥A.indices → Circle)
local notation "D" => facetAuthorDilation A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "FQ" => facetAuthorQuotientHomeomorph A

theorem raw_actual_dilation_literal_scalar (w : EA) (i : ↥A.indices) :
    D w i = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * w i :=
  (facetAuthorDilation_apply A w i).trans Complex.real_smul

theorem raw_actual_inverse_dilation_literal_scalar (z : EA) (i : ↥A.indices) :
    (D).symm z i = (((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) : ℂ) * z i :=
  (facetAuthorDilation_inv_apply A z i).trans Complex.real_smul

theorem raw_same_affine_coordinate_pi_exact (w : EA) (i : ↥A.indices) :
    A.bounds i.val - Real.pi * Complex.normSq (w i) =
      A.bounds i.val - Complex.normSq (D w i) / 2 :=
  facetAuthorMomentCoordinate_eq_normalized A w i

theorem raw_same_physical_covector_not_scaled (w : EA) (q : V) :
    (q ∈ P ∧ ∀ i : ↥A.indices,
      q (realRow (A.rows i.val)) = A.bounds i.val - Real.pi * Complex.normSq (w i)) ↔
    facetFeasibleCovectorGraph A (D w) q :=
  facetAuthorFeasibleCovectorGraph_iff_normalized A w q

theorem raw_same_normal_kernel_level_literal (w : EA) :
    (∀ a : ↥A.indices → ℝ, facetRealNormal A a = 0 →
      (∑ i, a i * (A.bounds i.val - Real.pi * Complex.normSq (w i))) = 0) ↔
    facetAffineKernelLevel A (D w) :=
  facetAuthorAffineKernelLevel_iff_normalized A w

theorem raw_native_author_standard_area (w u v : EA) :
    Form.eval₂ (facetAuthorAmbientSymplecticForm A).form w u v =
      ∑ i, ((u i).re * (v i).im - (u i).im * (v i).re) :=
  facetAuthorAmbientNativeForm_eval A w u v

theorem raw_native_full_ambient_symplectomorphism :
    IsSymplectomorphism (facetAuthorAmbientSymplecticForm A)
      (facetNormalizedAmbientSymplecticForm A) (facetAuthorAmbientDiffeomorph A) :=
  facetAuthorAmbientDilation_isSymplectomorphism A

theorem raw_native_pullback_of_exact_earlier_form :
    Form.pullback (E := EA) (F := EA) (D : EA → EA) (facetBookAmbientNativeForm A) =
      (facetAuthorAmbientSymplecticForm A).form :=
  facetAuthorDilation_native_pullback A

theorem raw_actual_level_same_full_phase (g : G) (w : facetAuthorLevel A) :
    L (facetAuthorLevelRotation A g w) = facetLevelRotation A g (L w) :=
  facetAuthorLevelHomeomorph_rotation A g w

theorem raw_actual_same_kernel_orbits (w w' : facetAuthorLevel A) :
    (facetAuthorOrbitRel A).r w w' ↔ (facetOrbitRel A).r (L w) (L w') :=
  facetAuthorLevelHomeomorph_orbit_iff A w w'

theorem raw_actual_quotient_dilation_on_every_phase_representative (g : G) (w : facetAuthorLevel A) :
    FQ (Quotient.mk (facetAuthorOrbitRel A) (facetAuthorLevelRotation A g w)) =
    Quotient.mk (facetOrbitRel A) (facetLevelRotation A g (L w)) :=
  facetAuthorQuotientHomeomorph_mk_rotation A g w

#print axioms raw_actual_dilation_literal_scalar
#print axioms raw_actual_inverse_dilation_literal_scalar
#print axioms raw_same_affine_coordinate_pi_exact
#print axioms raw_same_physical_covector_not_scaled
#print axioms raw_same_normal_kernel_level_literal
#print axioms raw_native_author_standard_area
#print axioms raw_native_full_ambient_symplectomorphism
#print axioms raw_native_pullback_of_exact_earlier_form
#print axioms raw_actual_level_same_full_phase
#print axioms raw_actual_same_kernel_orbits
#print axioms raw_actual_quotient_dilation_on_every_phase_representative
end RawActualFacetAuthorAmbientDilation

import CannasHarness.Chapter29ActualFacetAuthorLevelDilation
import CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators ContDiff
namespace CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetVertexActiveIndependence
open CannasHarness.Chapter29ActualFacetAllZeroRegularCharts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "EA" => (↥A.indices → ℂ)
local notation "CT" => facetRestrictedMomentTarget A
local notation "N" => facetNormalKernel A
local notation "D" => facetAuthorDilation A
local notation "W" => facetAuthorLevel A
local notation "L" => facetAuthorLevelHomeomorph A
local instance facetAuthorTargetNorm (B : ActualPrimitiveFacetPresentation K I P) :
    NormedAddCommGroup (facetRestrictedMomentTarget B) := inferInstance
local instance facetAuthorTargetSpace (B : ActualPrimitiveFacetPresentation K I P) :
    NormedSpace ℝ (facetRestrictedMomentTarget B) := inferInstance

/-- The author's affine moment restricted to the unchanged original
real normal kernel, literally λᵢ−π|wᵢ|² in every component. -/
def facetAuthorRestrictedMoment (w : EA) : CT :=
  facetDualPairing A (facetAuthorMomentCoordinate A w)

local notation "νw" => facetAuthorRestrictedMoment A
local notation "νz" => facetRestrictedMoment A

theorem facetAuthorRestrictedMoment_value (w : EA) (a : N) :
    νw w a = ∑ i, a.val i * (A.bounds i.val - Real.pi * Complex.normSq (w i)) :=
  facetDualPairing_eval A _ a

theorem facetAuthorRestrictedMoment_eq_comp : νw = νz ∘ (D : EA → EA) := by
  funext w
  apply ContinuousLinearMap.ext
  intro a
  change νw w a = νz (D w) a
  rw [facetAuthorRestrictedMoment_value,facetRestrictedMoment_value]
  exact facetAuthorAffineValue_eq_normalized A w a.val

theorem facetAuthorRestrictedMoment_zero_iff (w : EA) :
    νw w = 0 ↔ facetAuthorAffineKernelLevel A w := by
  rw [facetAuthorRestrictedMoment_eq_comp,Function.comp_apply,facetRestrictedMoment_zero_iff]
  exact (facetAuthorAffineKernelLevel_iff_normalized A w).symm

theorem facetAuthorRestrictedMoment_contDiff : ContDiff ℝ ∞ νw := by
  rw [facetAuthorRestrictedMoment_eq_comp]
  exact (facetRestrictedMoment_contDiff A).comp (D).toContinuousLinearMap.contDiff

def facetAuthorRestrictedMomentJet (w : EA) : EA →L[ℝ] CT :=
  (facetRestrictedMomentJet A (D w)).comp (D).toContinuousLinearMap

local notation "JW" => facetAuthorRestrictedMomentJet A

theorem facetAuthorRestrictedMoment_hasFDerivAt (w : EA) :
    HasFDerivAt νw (JW w) w := by
  rw [facetAuthorRestrictedMoment_eq_comp]
  exact (facetRestrictedMoment_hasFDerivAt A (D w)).comp w (facetAuthorDilation_hasFDerivAt A w)

theorem facetAuthorRestrictedMoment_fderiv (w : EA) :
    fderiv ℝ νw w = JW w :=
  (facetAuthorRestrictedMoment_hasFDerivAt A w).fderiv

theorem facetAuthorRestrictedMomentJet_value (w u : EA) (a : N) :
    JW w u a =
      -((2 * Real.pi) * ∑ i, a.val i * ((w i).re * (u i).re + (w i).im * (u i).im)) := by
  rw [facetAuthorRestrictedMomentJet,ContinuousLinearMap.comp_apply,facetRestrictedMomentJet_value]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change a.val i * ((D w i).re * (D u i).re + (D w i).im * (D u i).im) = _
  simp only [facetAuthorDilation_apply,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  calc
    _ = facetAuthorDilationScale ^ 2 *
        (a.val i * ((w i).re * (u i).re + (w i).im * (u i).im)) := by ring
    _ = _ := by rw [facetAuthorDilationScale_sq]

/-- Regularity of the true author's moment on every point of its own
zero carrier, not a replacement level or an assumed submersion. -/
theorem facetAuthorRestrictedMomentJet_onto (hP : IsCompact P)
    (hV : FacetVertexActiveIndependent A) (w : W) :
    Surjective (JW w.val) := by
  have h : Surjective (facetRestrictedMomentJet A (D w.val)) :=
    facetAllNativeZeroJet_onto A hP hV (L w)
  exact h.comp (D).surjective

abbrev facetAuthorZeroTangentKernel (w : EA) := (JW w).ker
local notation "KW" => facetAuthorZeroTangentKernel A

theorem facetAuthorZeroTangentKernel_map (w : EA) :
    (KW w).map (D).toLinearEquiv.toLinearMap = facetLevelTangentKernel A (D w) := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro hv
    refine ⟨(D).symm v,?_,(D).apply_symm_apply v⟩
    change facetRestrictedMomentJet A (D w) (D ((D).symm v)) = 0
    rwa [(D).apply_symm_apply]

/-- Actual linear equivalence of the two kernels, induced solely by D. -/
def facetAuthorKernelDilation (w : EA) : KW w ≃L[ℝ] facetLevelTangentKernel A (D w) :=
  (D).ofSubmodules _ _ (facetAuthorZeroTangentKernel_map A w)

theorem facetAuthorKernelDilation_apply (w : EA) (u : KW w) :
    (facetAuthorKernelDilation A w u).val = D u.val :=
  (D).ofSubmodules_apply (facetAuthorZeroTangentKernel_map A w) u

theorem facetAuthorKernelDilation_symm_apply (w : EA)
    (v : facetLevelTangentKernel A (D w)) :
    ((facetAuthorKernelDilation A w).symm v).val = (D).symm v.val :=
  (D).ofSubmodules_symm_apply (facetAuthorZeroTangentKernel_map A w) v

#print axioms facetAuthorRestrictedMoment_value
#print axioms facetAuthorRestrictedMoment_eq_comp
#print axioms facetAuthorRestrictedMoment_zero_iff
#print axioms facetAuthorRestrictedMoment_contDiff
#print axioms facetAuthorRestrictedMoment_hasFDerivAt
#print axioms facetAuthorRestrictedMoment_fderiv
#print axioms facetAuthorRestrictedMomentJet_value
#print axioms facetAuthorRestrictedMomentJet_onto
#print axioms facetAuthorZeroTangentKernel_map
#print axioms facetAuthorKernelDilation_apply
#print axioms facetAuthorKernelDilation_symm_apply
end CannasHarness.Chapter29ActualFacetAuthorZeroMomentJet

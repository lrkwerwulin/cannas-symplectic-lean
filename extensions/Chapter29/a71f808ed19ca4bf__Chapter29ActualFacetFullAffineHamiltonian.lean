import CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
import CannasHarness.Chapter29ActualFacetBookCharacteristicLinear

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 800000
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetFullAffineHamiltonian
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetNativeZeroJet
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Vel" => facetActualStockPeriodAmbientVelocity A

/-- Pair the genuine full vector of affine coordinate values with any
real direction, not just with one in the normal kernel. -/
def facetFullAffinePairing (a : Vg) : Vg →L[ℝ] ℝ :=
  ∑ i : ↥A.indices, a i • (ContinuousLinearMap.proj i : Vg →L[ℝ] ℝ)

theorem facetFullAffinePairing_apply (a f : Vg) :
    facetFullAffinePairing A a f = ∑ i, a i * f i := by
  simp only [facetFullAffinePairing,sum_apply,
    smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]

def facetFullAffineValueJet (z : Eamb) (a : Vg) : Eamb →L[ℝ] ℝ :=
  (facetFullAffinePairing A a).comp (facetAffineJet A z)

local notation "J" => facetFullAffineValueJet A

/-- Differentiate the actual original affine normal pairing with its
unchanged constants and negative half-square, using the true full
ambient affine-component derivative rather than a kernel equation. -/
theorem facetFullAffineValue_hasFDerivAt (z : Eamb) (a : Vg) :
    HasFDerivAt (fun y : Eamb ↦ facetAffineValue A y a) (J z a) z := by
  let L := facetFullAffinePairing A a
  have h : HasFDerivAt (L ∘ facetAffineComponents A) (J z a) z :=
    L.hasFDerivAt.comp z (facetAffineComponents_hasFDerivAt A z)
  have he : L ∘ facetAffineComponents A = fun y : Eamb ↦ facetAffineValue A y a :=
    funext (fun y ↦ facetFullAffinePairing_apply A a (facetAffineComponents A y))
  rwa [he] at h

theorem facetFullAffineValueJet_eval (z w : Eamb) (a : Vg) :
    J z a w = -(∑ i, a i * ((z i).re * (w i).re + (z i).im * (w i).im)) := by
  rw [facetFullAffineValueJet,ContinuousLinearMap.comp_apply,facetFullAffinePairing_apply,
    ← Finset.sum_neg_distrib]
  simp only [facetAffineJet_value,mul_neg]

/-- The true book tensor has coefficient 1/(2π). Contracting the true
positive period-one level velocity cancels precisely that coefficient
and gives the negative half-square jet in all real directions. -/
theorem facetActualFullAmbientBookHamiltonian (z w : Eamb) (a : Vg) :
    facetBookAmbientTensorCLM A (Vel z a) w = J z a w := by
  rw [facetBookAmbientTensorCLM_eval,facetFullAffineValueJet_eval,facetAmbientStandardTensor]
  have h : (∑ i, ((Vel z a i).re * (w i).im - (Vel z a i).im * (w i).re)) =
      ∑ i, (2 * Real.pi) * (-(a i * ((z i).re * (w i).re + (z i).im * (w i).im))) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [facetActualStockPeriodAmbientVelocity,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      sub_zero,zero_add,add_zero,zero_sub]
    ring
  rw [h,← Finset.mul_sum,inv_mul_cancel_left₀ (by positivity),Finset.sum_neg_distrib]

#print axioms facetFullAffinePairing_apply
#print axioms facetFullAffineValue_hasFDerivAt
#print axioms facetFullAffineValueJet_eval
#print axioms facetActualFullAmbientBookHamiltonian
end CannasHarness.Chapter29ActualFacetFullAffineHamiltonian

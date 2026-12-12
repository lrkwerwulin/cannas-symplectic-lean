import CannasHarness.Chapter11HoferNativeActualReflectedCRTestCutoff
import Mathlib.MeasureTheory.Group.Integral

/-! A literal finite-difference Stokes precursor on the actual
product Lebesgue plane. A forward difference on u and a backward
difference on v have the exact integrated mixed symmetry. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 660000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRTranslatedDifference (u : P→ℝ) (a : P) (z : P) : ℝ :=
  u (z+a)-u z

def nativeHoferCRDifferenceQuotient (u : P→ℝ) (e : P) (h : ℝ) (z : P) : ℝ :=
  h⁻¹ * nativeHoferCRTranslatedDifference u (h • e) z

theorem native_hofer_CR_difference_quotient_continuous
    (u : P→ℝ) (hu : Continuous u) (e : P) (h : ℝ) :
    Continuous (nativeHoferCRDifferenceQuotient u e h) :=
  continuous_const.mul ((hu.comp (continuous_id.add continuous_const)).sub hu)

private theorem native_hofer_CR_integrable_translated_pair
    (u v : P→ℝ) (hu : Continuous u) (hv : Continuous v) (hK : HasCompactSupport u) (a b : P) :
    Integrable (fun z=>u (z+a)*v (z+b)) ν := by
  have hu' : Continuous (fun z=>u (z+a)) := hu.comp (continuous_id.add continuous_const)
  have hv' : Continuous (fun z=>v (z+b)) := hv.comp (continuous_id.add continuous_const)
  have hKu : HasCompactSupport (fun z=>u (z+a)) := hK.comp_homeomorph (Homeomorph.addRight a)
  exact (hu'.mul hv').integrable_of_hasCompactSupport (hKu.mul_right)

theorem native_hofer_CR_integral_translate_pair (u v : P→ℝ) (a b : P) :
    (∫ z,u (z+a)*v (z+b) ∂ν)=∫ z,u z*v (z+(b-a)) ∂ν := by
  let F : P→ℝ := fun z=>u z*v (z+(b-a))
  calc
    _ = ∫ z,F (z+a) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by
        change u (z+a)*v (z+b)=u (z+a)*v ((z+a)+(b-a))
        rw [show (z+a)+(b-a)=z+b by abel]
    _ = ∫ z,F z ∂ν := integral_add_right_eq_self (μ:=ν) F a
    _ = _ := rfl

/-- Translation shifts onto the other factor and makes the two actual
opposite-sign increment products have the same integral. -/
theorem native_hofer_CR_integral_opposite_translated_differences_commute
    (u v : P→ℝ) (hu : Continuous u) (hv : Continuous v) (hK : HasCompactSupport u) (a b : P) :
    (∫ z,nativeHoferCRTranslatedDifference u a z*nativeHoferCRTranslatedDifference v (-b) z ∂ν)=
      ∫ z,nativeHoferCRTranslatedDifference u b z*nativeHoferCRTranslatedDifference v (-a) z ∂ν := by
  let G (p q : P) : P→ℝ := fun z=>u (z+p)*v (z+q)
  let Z (p : P) : ℝ := ∫ z,u z*v (z+p) ∂ν
  have hi (p q : P) : Integrable (G p q) ν := native_hofer_CR_integrable_translated_pair u v hu hv hK p q
  have hCalc (p q : P) :
      (∫ z,nativeHoferCRTranslatedDifference u p z*nativeHoferCRTranslatedDifference v (-q) z ∂ν)=
        (Z (-q-p)-Z (-p))-(Z (-q)-Z 0) := by
    have hEq : (fun z=>nativeHoferCRTranslatedDifference u p z*nativeHoferCRTranslatedDifference v (-q) z)=
        (G p (-q)-G p 0)-(G 0 (-q)-G 0 0) := by
      funext z
      simp only [nativeHoferCRTranslatedDifference,Pi.sub_apply,G,add_zero]
      ring
    rw [hEq,integral_sub' ((hi p (-q)).sub (hi p 0)) ((hi 0 (-q)).sub (hi 0 0)),
      integral_sub' (hi p (-q)) (hi p 0),integral_sub' (hi 0 (-q)) (hi 0 0)]
    simp only [G,Z,native_hofer_CR_integral_translate_pair,zero_sub,sub_zero]
  rw [hCalc a b,hCalc b a,show -b-a= -a-b by abel]
  ring

/-- The actual normalized difference formula used in the C¹ limit:
forward on the first factor, backward on the second. -/
theorem native_hofer_CR_integral_difference_quotient_commute
    (u v : P→ℝ) (hu : Continuous u) (hv : Continuous v) (hK : HasCompactSupport u) (h : ℝ) :
    (∫ z,nativeHoferCRDifferenceQuotient u domainS h z*nativeHoferCRDifferenceQuotient v domainT (-h) z ∂ν)=
      ∫ z,nativeHoferCRDifferenceQuotient u domainT h z*nativeHoferCRDifferenceQuotient v domainS (-h) z ∂ν := by
  have hScale (p q : P) :
      (∫ z,nativeHoferCRDifferenceQuotient u p h z*nativeHoferCRDifferenceQuotient v q (-h) z ∂ν)=
      (h⁻¹*(-h)⁻¹) * (∫ z,nativeHoferCRTranslatedDifference u (h • p) z *
        nativeHoferCRTranslatedDifference v (-(h • q)) z ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun z=>by
      simp only [nativeHoferCRDifferenceQuotient,neg_smul]
      ring
  rw [hScale domainS domainT,hScale domainT domainS,
    native_hofer_CR_integral_opposite_translated_differences_commute u v hu hv hK (h • domainS) (h • domainT)]

#print axioms native_hofer_CR_integral_translate_pair
#print axioms native_hofer_CR_integral_opposite_translated_differences_commute
#print axioms native_hofer_CR_integral_difference_quotient_commute
end CannasHarness.Smooth.Ch11HoferNativeBoundary

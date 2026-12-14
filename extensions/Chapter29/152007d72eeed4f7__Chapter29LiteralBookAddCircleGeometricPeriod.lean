import CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
import CannasHarness.Chapter29LiteralBookSpherePhaseClock
import Mathlib.Topology.Instances.AddCircle.Real

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Function Topology Complex
open scoped ComplexConjugate
namespace CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock

local notation "c" => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

/-- Exact calibration of the stock additive period-one class with the
geometric phase physically used by the author-coordinate example. -/
theorem literalBookAddCircle_same_geometric_phase (t s : ℝ) :
    (t : BookAddCircle) = (s : BookAddCircle) ↔ bookSpherePeriodPhase t = bookSpherePeriodPhase s := by
  constructor
  · intro h
    have hh : c (t-s) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hh
    have hh' : (z : ℝ) = t-s := by simpa [zsmul_eq_mul] using hz
    apply Subtype.ext
    exact (phaseClock_eq_iff_int t s).mpr ⟨z,by linarith⟩
  · intro h
    obtain ⟨z,hz⟩ := (phaseClock_eq_iff_int t s).mp (congrArg Subtype.val h)
    have hh : c (t-s) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
      ⟨z,by simp only [zsmul_eq_mul,mul_one]; linarith⟩
    rw [map_sub] at hh
    exact sub_eq_zero.mp hh

def literalBookGeometricOfAddCircle : BookAddCircle → BookUnitPhase :=
  Quotient.lift bookSpherePeriodPhase (fun t s h =>
    (literalBookAddCircle_same_geometric_phase t s).mp (Quotient.sound h))

theorem literalBookGeometricOfAddCircle_real (t : ℝ) :
    literalBookGeometricOfAddCircle (t : BookAddCircle) = bookSpherePeriodPhase t := rfl

theorem literalBookGeometricOfAddCircle_continuous :
    Continuous literalBookGeometricOfAddCircle := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.mpr
  change Continuous bookSpherePeriodPhase
  exact (bookSpherePoleCharacter_contDiff false).continuous.subtype_mk _

theorem literalBookGeometricOfAddCircle_bijective : Bijective literalBookGeometricOfAddCircle := by
  constructor
  · intro a b hab
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) b
    exact (literalBookAddCircle_same_geometric_phase t s).mpr hab
  · intro u
    obtain ⟨t,rfl⟩ := phaseClock_surjective u
    exact ⟨(t : BookAddCircle),literalBookGeometricOfAddCircle_real t⟩

/-- Not a new circle carrier or a choice of a continuous real angle:
it is the native quotient topology compared to the actual geometric
unit complex phase. -/
def literalBookAddCircleGeometricHomeo : BookAddCircle ≃ₜ BookUnitPhase := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := Equiv.ofBijective literalBookGeometricOfAddCircle literalBookGeometricOfAddCircle_bijective
  exact Continuous.homeoOfEquivCompactToT2 (f := e) literalBookGeometricOfAddCircle_continuous

theorem literalBookAddCircleGeometricHomeo_real (t : ℝ) :
    literalBookAddCircleGeometricHomeo (t : BookAddCircle) = bookSpherePeriodPhase t := rfl

theorem literalBookAddCircleGeometricHomeo_add_val (a b : BookAddCircle) :
    (literalBookAddCircleGeometricHomeo (a+b)).val =
      (literalBookAddCircleGeometricHomeo a).val * (literalBookAddCircleGeometricHomeo b).val := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) a
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℝ)) b
  exact phaseClock_add t s

theorem literalBookAddCircleGeometricHomeo_neg_val (a : BookAddCircle) :
    (literalBookAddCircleGeometricHomeo (-a)).val =
      conj (literalBookAddCircleGeometricHomeo a).val := by
  let u := literalBookAddCircleGeometricHomeo a
  have hu : u.val ≠ 0 := by
    intro e
    have h := bookPhase_norm u
    rw [e,norm_zero] at h
    exact zero_ne_one h
  apply mul_right_cancel₀ hu
  calc
    _ = (literalBookAddCircleGeometricHomeo (-a+a)).val :=
      (literalBookAddCircleGeometricHomeo_add_val (-a) a).symm
    _ = 1 := by
      rw [neg_add_cancel]
      exact bookSpherePoleCharacter_zero false
    _ = conj u.val * u.val := by
      rw [mul_comm,Complex.mul_conj,bookPhase_normSq,Complex.ofReal_one]

#print axioms literalBookAddCircle_same_geometric_phase
#print axioms literalBookGeometricOfAddCircle_continuous
#print axioms literalBookGeometricOfAddCircle_bijective
#print axioms literalBookAddCircleGeometricHomeo
#print axioms literalBookAddCircleGeometricHomeo_real
#print axioms literalBookAddCircleGeometricHomeo_add_val
#print axioms literalBookAddCircleGeometricHomeo_neg_val
end CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod

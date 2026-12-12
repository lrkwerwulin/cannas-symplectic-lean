import CannasHarness.Chapter05NativeIntegrableTwist
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology MeasureTheory
namespace CannasHarness.Ch05OppositeTwistRawGate
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing
  Ch05CanonicalClosedAnnulusIntersection Ch05NativeIntegrableTwist

theorem RAW_general_lift_angular_only (e : ClosedAnnulus → ClosedAnnulus)
    (F : ActualLift e)
    (hlower : ∀ x, (F.toFun (x, bottomRadius)).1 < x)
    (hupper : ∀ x, x < (F.toFun (x, topRadius)).1) (x : ℝ) :
    ∃ r : Radius, (r : ℝ) ∈ Ioo (-1) 1 ∧
      (e ((x : AddCircle (1 : ℝ)), r)).1 = (x : AddCircle (1 : ℝ)) :=
  original_annulus_angular_crossing F hlower hupper x

theorem RAW_constructed_standard_area_and_boundaries
    (τ : Radius → ℝ) (hτ : Continuous τ) :
    MeasurePreserving (integrableTwist τ hτ) closedAnnulusArea closedAnnulusArea ∧
    (∀ p, (((integrableTwist τ hτ) p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1) ∧
    (∀ p, (((integrableTwist τ hτ) p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1) :=
  ⟨integrableTwist_preserves_standard_area τ hτ, integrableTwist_preserves_boundaries τ hτ⟩

theorem RAW_integrable_two_genuine_points (τ : Radius → ℝ) (hτ : Continuous τ)
    (hopposite : (τ bottomRadius < 0 ∧ 0 < τ topRadius) ∨
      (0 < τ bottomRadius ∧ τ topRadius < 0)) :
    ∃ p q : ClosedAnnulus, p ≠ q ∧ integrableTwist τ hτ p = p ∧
      integrableTwist τ hτ q = q :=
  integrableTwist_two_fixed_points_of_opposite τ hτ hopposite

#print axioms RAW_general_lift_angular_only
#print axioms RAW_constructed_standard_area_and_boundaries
#print axioms RAW_integrable_two_genuine_points
end CannasHarness.Ch05OppositeTwistRawGate

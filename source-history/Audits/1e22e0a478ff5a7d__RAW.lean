import CannasHarness.Chapter05OriginalNativePoincareBirkhoff

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory unitInterval
open CannasHarness
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05CanonicalClosedAnnulusIntersection Ch05OriginalNativePoincareBirkhoff
  Ch05ActualReturningDisks

/-- Raw original scope: the conclusions are actual, distinct points of
the literal compact annulus and actual fixed points of the input map. -/
theorem Cannas_chapter05_theorem54_raw
    (e : (AddCircle (1:ℝ) × Icc (-1:ℝ) 1) ≃ₜ (AddCircle (1:ℝ) × Icc (-1:ℝ) 1))
    (F : ActualLift e)
    (hlo : ∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1)
    (hhi : ∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)
    (hArea : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (hTwist :
      ((∀ x, (F.toFun (x,bottomRadius)).1 < x) ∧
       (∀ x, x < (F.toFun (x,topRadius)).1)) ∨
      ((∀ x, x < (F.toFun (x,bottomRadius)).1) ∧
       (∀ x, (F.toFun (x,topRadius)).1 < x))) :
    ∃ x y, x ≠ y ∧ e x=x ∧ e y=y :=
  native_poincare_birkhoff_two_distinct_fixed_points e F ⟨hlo,hhi⟩ hArea hTwist

#print axioms Cannas_chapter05_theorem54_raw

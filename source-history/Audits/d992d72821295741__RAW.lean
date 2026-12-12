import CannasHarness.Chapter05AnnulusRotationCalibration

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology MeasureTheory
namespace CannasHarness.Ch05AnnulusIntersectionRawGate
open Ch05AnnulusGraphTopology Ch05CanonicalClosedAnnulusIntersection
  Ch05AnnulusRotationCalibration

theorem RAW_actual_standard_area (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (he : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (hbottom : ∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1)
    (htop : ∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)
    (f : AddCircle (1 : ℝ) → ℝ) (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    ∃ c d, e (c, ⟨f c, (hb c).1.le, (hb c).2.le⟩) =
      (d, ⟨f d, (hb d).1.le, (hb d).2.le⟩) :=
  standard_area_graph_intersection e he hbottom htop f hf hb

theorem RAW_area_two : closedAnnulusArea univ = 2 := closedAnnulusArea_mass

theorem RAW_real_no_fixed_point : ¬ ∃ p : ClosedAnnulus, halfRotation p = p := by
  rintro ⟨p, hp⟩
  exact halfRotation_has_no_fixed_point p hp

#print axioms RAW_actual_standard_area
#print axioms RAW_area_two
#print axioms RAW_real_no_fixed_point
end CannasHarness.Ch05AnnulusIntersectionRawGate

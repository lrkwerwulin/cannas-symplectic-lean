import CannasHarness.Chapter05CanonicalClosedAnnulusIntersection

/-! Scope calibration: even actual standard-area, boundary-preserving annulus
maps satisfying the graph intersection result need not have any fixed points.
The opposite-boundary-twist hypothesis of Poincaré–Birkhoff cannot be dropped. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05AnnulusRotationCalibration
open Ch05AnnulusGraphTopology Ch05CanonicalClosedAnnulusIntersection

/-- The actual half-turn of the circle, acting trivially on the radius. -/
def halfRotation : ClosedAnnulus ≃ₜ ClosedAnnulus :=
  (Homeomorph.addRight ((1 / 2 : ℝ) : AddCircle (1 : ℝ))).prodCongr (Homeomorph.refl _)

@[simp] theorem halfRotation_apply (p : ClosedAnnulus) :
    halfRotation p = (p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), p.2) := rfl

theorem halfRotation_preserves_standard_area :
    MeasurePreserving halfRotation closedAnnulusArea closedAnnulusArea := by
  letI := radialArea_finite
  exact (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
    ((1 / 2 : ℝ) : AddCircle (1 : ℝ))).prod (MeasurePreserving.id radialArea)

theorem halfRotation_preserves_boundaries :
    (∀ p, ((halfRotation p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1) ∧
    (∀ p, ((halfRotation p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1) := by
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem halfRotation_has_no_fixed_point (p : ClosedAnnulus) : halfRotation p ≠ p := by
  intro hp
  have hadd : p.1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = p.1 :=
    congrArg Prod.fst hp
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    add_left_cancel (a := p.1) (by simpa only [add_zero] using hadd)
  have hz : (1 / 2 : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp hhalf
  norm_num at hz

/-- The new intersection theorem applies to an actual map with no fixed
point; its two circle coordinates must not be silently identified. -/
theorem halfRotation_graph_intersection
    (f : AddCircle (1 : ℝ) → ℝ) (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    ∃ c d, halfRotation (graphPoint f hb c) = graphPoint f hb d :=
  standard_area_graph_intersection halfRotation halfRotation_preserves_standard_area
    halfRotation_preserves_boundaries.1 halfRotation_preserves_boundaries.2 f hf hb

#print axioms halfRotation_preserves_standard_area
#print axioms halfRotation_preserves_boundaries
#print axioms halfRotation_has_no_fixed_point
#print axioms halfRotation_graph_intersection
end CannasHarness.Ch05AnnulusRotationCalibration

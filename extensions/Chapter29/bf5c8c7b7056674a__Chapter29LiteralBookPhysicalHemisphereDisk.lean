import CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift
import CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhysicalLatitude
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookSpherePhysicalClutchingOverlap
open CannasHarness.Chapter29LiteralBookAuthorSphereEquatorClutching
open CannasHarness.Chapter29LiteralBookPhaseDiskRadialMesh
open CannasHarness.Chapter29LiteralBookPhysicalPhaseDiskLift

def bookPhysicalHemisphereSet (b : Bool) : Set BookRoundSphere :=
  {p | if b then bookSphereHeight p ≤ 0 else 0 ≤ bookSphereHeight p}

abbrev BookPhysicalHemisphere (b : Bool) := ↥(bookPhysicalHemisphereSet b)

theorem bookPhysicalHemisphere_mem_chart (b : Bool) (p : BookPhysicalHemisphere b) :
    p.val ∈ bookAuthorSphereChartOpen b := by
  cases b
  · have hp : 0 ≤ bookSphereHeight p.val := p.property
    change -1 < bookSphereHeight p.val
    linarith
  · have hp : bookSphereHeight p.val ≤ 0 := p.property
    change p.val ∈ bookSouthSphereChart.source
    rw [bookSouthSphereChart_source]
    change bookSphereHeight p.val < 1
    linarith

def bookPhysicalHemisphereChartPoint (b : Bool) (p : BookPhysicalHemisphere b) :
    bookAuthorSphereChartOpen b :=
  ⟨p.val,bookPhysicalHemisphere_mem_chart b p⟩

theorem bookPhysicalHemisphereChartPoint_continuous (b : Bool) :
    Continuous (bookPhysicalHemisphereChartPoint b) :=
  continuous_subtype_val.subtype_mk _

private theorem bookNorthSphere_inverseHeight_nonneg_iff (z : ℂ) :
    0 ≤ bookNorthSphereInverseHeight z ↔ ‖z‖ ≤ 1 := by
  unfold bookNorthSphereInverseHeight
  simp only [le_div_iff₀ (bookRoundSphereDenominator_pos z),zero_mul,Complex.normSq_eq_norm_sq]
  simpa only [sub_nonneg,one_pow] using (sq_le_sq₀ (norm_nonneg z) (zero_le_one : (0 : ℝ) ≤ 1))

/-- It is the inverse of the very same sphere chart that sends
the literal closed unit disk exactly to the appropriate closed half. -/
theorem bookPhysicalHemisphere_inverse_mem_iff (b : Bool) (z : ℂ) :
    (bookSphereTwoCharts b).symm z ∈ bookPhysicalHemisphereSet b ↔
      z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right]
  cases b
  · change 0 ≤ bookNorthSphereInverseHeight z ↔ _
    exact bookNorthSphere_inverseHeight_nonneg_iff z
  · change bookSphereHeight (bookSouthSphereChart.symm z) ≤ 0 ↔ _
    rw [bookSouthSphereChart_symm_apply,bookSphereHalfTurn_height,neg_nonpos]
    exact bookNorthSphere_inverseHeight_nonneg_iff z

/-- The compact stereographic disk is the actual closed hemisphere,
with its inherited sphere topology and the same open-chart formula. -/
def bookPhysicalHemisphereDiskHomeomorph (b : Bool) :
    BookPhysicalHemisphere b ≃ₜ BookClosedComplexDisk where
  toFun p := ⟨bookSphereTwoCharts b p.val, (bookPhysicalHemisphere_inverse_mem_iff b _).mp (by
    rw [(bookSphereTwoCharts b).left_inv (bookPhysicalHemisphere_mem_chart b p)]
    exact p.property)⟩
  invFun z := ⟨(bookSphereTwoCharts b).symm z.val,(bookPhysicalHemisphere_inverse_mem_iff b _).mpr z.property⟩
  left_inv p := Subtype.ext ((bookSphereTwoCharts b).left_inv (bookPhysicalHemisphere_mem_chart b p))
  right_inv z := Subtype.ext ((bookSphereTwoCharts b).right_inv (by rw [bookSphereTwoCharts_target]; exact mem_univ z.val))
  continuous_toFun := by
    exact ((bookSphereTwoCharts b).continuousOn.comp_continuous continuous_subtype_val
      (bookPhysicalHemisphere_mem_chart b)).subtype_mk _
  continuous_invFun := by
    exact ((bookSphereTwoCharts b).continuousOn_symm.comp_continuous continuous_subtype_val
      (fun z : BookClosedComplexDisk => by rw [bookSphereTwoCharts_target]; exact mem_univ z.val)).subtype_mk _

theorem bookPhysicalHemisphereDiskHomeomorph_apply (b : Bool) (p : BookPhysicalHemisphere b) :
    (bookPhysicalHemisphereDiskHomeomorph b p).val = bookSphereTwoCharts b p.val := rfl

theorem bookPhysicalHemisphereDiskHomeomorph_symm_apply (b : Bool) (z : BookClosedComplexDisk) :
    ((bookPhysicalHemisphereDiskHomeomorph b).symm z).val = (bookSphereTwoCharts b).symm z.val := rfl

def bookPhysicalEquatorHemisphere (b : Bool) (p : BookPhysicalLatitude 0) : BookPhysicalHemisphere b :=
  ⟨p.val,by
    cases b
    · change 0 ≤ bookSphereHeight p.val
      exact p.property.ge
    · change bookSphereHeight p.val ≤ 0
      exact p.property.le⟩

theorem bookPhysicalEquatorHemisphere_continuous (b : Bool) : Continuous (bookPhysicalEquatorHemisphere b) :=
  continuous_subtype_val.subtype_mk _

theorem bookPhysicalHemisphere_has_continuous_realLift (b : Bool)
    (f : BookPhysicalHemisphere b → BookUnitPhase) (hf : Continuous f) :
    ∃ l : BookPhysicalHemisphere b → ℝ, Continuous l ∧
      ∀ p, bookSpherePeriodPhase (l p) = f p := by
  let e := bookPhysicalHemisphereDiskHomeomorph b
  obtain ⟨l,hl,he⟩ := bookPhysicalPhaseDisk_has_continuous_realLift (f ∘ e.symm)
    (hf.comp e.symm.continuous)
  refine ⟨l ∘ e,hl.comp e.continuous,?_⟩
  intro p
  simpa only [Function.comp_apply,e.symm_apply_apply p] using he (e p)

#print axioms bookPhysicalHemisphere_mem_chart
#print axioms bookPhysicalHemisphereChartPoint_continuous
#print axioms bookPhysicalHemisphere_inverse_mem_iff
#print axioms bookPhysicalHemisphereDiskHomeomorph
#print axioms bookPhysicalHemisphereDiskHomeomorph_apply
#print axioms bookPhysicalHemisphereDiskHomeomorph_symm_apply
#print axioms bookPhysicalEquatorHemisphere_continuous
#print axioms bookPhysicalHemisphere_has_continuous_realLift
end CannasHarness.Chapter29LiteralBookPhysicalHemisphereDisk

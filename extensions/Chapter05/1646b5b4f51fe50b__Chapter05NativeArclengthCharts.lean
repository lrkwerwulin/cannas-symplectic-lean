import CannasHarness.Chapter05SmoothNativeMirrorReturn
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace CannasHarness.Smooth.Ch05NativeArclengthCharts
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus

/-- Native open-interval inclusion inverted, with its inherited topology. -/
def tangentialChart : OpenPartialHomeomorph ℝ TangentialInterval :=
  ((⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ).openPartialHomeomorphSubtypeCoe
    ⟨⟨0, by norm_num⟩⟩).symm

theorem tangentialChart_source : tangentialChart.source = Ioo (-1 : ℝ) 1 := by
  simp only [tangentialChart, OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

theorem tangentialChart_apply (a : ℝ) (ha : a ∈ Ioo (-1 : ℝ) 1) :
    tangentialChart a = ⟨a, ha⟩ := by
  apply Subtype.ext
  have h := tangentialChart.left_inv (by rw [tangentialChart_source]; exact ha)
  exact h

/-- TRUE native open partial quotient charts on R/Z times (-1,1).
Source is a one-turn OPEN strip, not a supplied or transported atlas. -/
def arclengthChart (cut : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) QuotientAnnulus :=
  (AddCircle.openPartialHomeomorphCoe (1 : ℝ) cut).prod tangentialChart

theorem arclengthChart_source (cut : ℝ) :
    (arclengthChart cut).source = Ioo cut (cut + 1) ×ˢ Ioo (-1 : ℝ) 1 := by
  simp only [arclengthChart, OpenPartialHomeomorph.prod_source, AddCircle.openPartialHomeomorphCoe_source,
    tangentialChart_source]

theorem arclengthChart_apply (cut : ℝ) (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    arclengthChart cut z = ((z.1 : AddCircle (1 : ℝ)), ⟨z.2, hz⟩) := by
  apply Prod.ext
  · rfl
  · exact tangentialChart_apply z.2 hz

theorem arclengthChart_inverse_value (cut : ℝ) (z : ℝ × ℝ)
    (hz : z.1 ∈ Ioo cut (cut + 1)) (hα : z.2 ∈ Ioo (-1 : ℝ) 1) :
    (arclengthChart cut).symm ((z.1 : AddCircle (1 : ℝ)), ⟨z.2, hα⟩) = z := by
  rw [← arclengthChart_apply cut z hα]
  exact (arclengthChart cut).left_inv (by rw [arclengthChart_source]; exact ⟨hz, hα⟩)

theorem arclengthChart_center_source (z : ℝ × ℝ) (hz : z.2 ∈ Ioo (-1 : ℝ) 1) :
    z ∈ (arclengthChart (z.1 - 1 / 2)).source := by
  rw [arclengthChart_source]
  exact ⟨by constructor <;> linarith, hz⟩

#print axioms tangentialChart_source
#print axioms tangentialChart_apply
#print axioms arclengthChart_source
#print axioms arclengthChart_apply
#print axioms arclengthChart_inverse_value
#print axioms arclengthChart_center_source
end CannasHarness.Smooth.Ch05NativeArclengthCharts

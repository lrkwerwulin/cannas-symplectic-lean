import CannasHarness.HW20ActualRowQuotientChart
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Actual two-center horizontal overlap transition for HW20(1):
it is section into the original row level followed by the other
representative coordinate on the actual open saturation. Both charts
have the stock quotient topology already checked separately. No
global differentiable quotient structure is registered. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientTransition

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualUnitaryOrbitJet
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceJet
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowOrbitWindow
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Z" => ActualRowZero ι κ
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "M" => ActualRowFixedModel ι κ
local instance rowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

variable {A B : ActualRowZero ι κ}
  {dA : ActualRowGaugeCoordinateChart A} {dB : ActualRowGaugeCoordinateChart B}
  {eA : ActualRowActionSliceCoordinateChart A dA} {eB : ActualRowActionSliceCoordinateChart B dB}

/-- Same actual quotient overlap, read in the first true physical
slice. The condition outside its horizontal open is not used. -/
def actualRowQuotientTransitionDomain (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) : Set (ActualRowHorizontal A) :=
  a.horizontal ∩ actualRowGaugeSliceParameter A dA ⁻¹' actualRowSaturatedSliceNeighborhood B dB eB b

theorem actualRowQuotientTransitionDomain_quotient (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    actualRowQuotientTransitionDomain a b = a.horizontal ∩
      (actualRowOrbitProject ∘ actualRowGaugeSliceParameter A dA) ⁻¹' actualRowOrbitNeighborhood b := by
  rw [actualRowQuotientTransitionDomain,← actualRowOrbitNeighborhood_preimage b,preimage_comp]

theorem actualRowQuotientTransitionDomain_open (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    IsOpen (actualRowQuotientTransitionDomain a b) :=
  (actualRowSaturatedSliceSection_smooth a).continuousOn.isOpen_inter_preimage
    a.open_horizontal (actualRowSaturatedSliceNeighborhood_open B dB eB b)

/-- The transition is the actual first physical section followed by
the actual second readout: it is not an imposed quotient transition. -/
def actualRowQuotientTransition (_a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    ActualRowHorizontal A → ActualRowHorizontal B :=
  actualRowSaturationReadout b ∘ actualRowGaugeSliceParameter A dA

theorem actualRowQuotientTransition_smooth (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    ContDiffOn ℝ ∞ (actualRowQuotientTransition a b) (actualRowQuotientTransitionDomain a b) :=
  ((actualRowSaturationReadout_smooth b).comp
    ((actualRowSaturatedSliceSection_smooth a).mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2).contDiffOn

/-- The overlap test used in the physical transition really places the
first chart's quotient point in the second true quotient neighborhood. -/
theorem actualRowQuotientTransition_class_mem (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB)
    (x : ActualRowHorizontal A) (hx : x ∈ actualRowQuotientTransitionDomain a b) :
    ((actualRowOrbitNeighborhoodHomeomorph a) ⟨x,hx.1⟩).val ∈ actualRowOrbitNeighborhood b := by
  rw [actualRowOrbitNeighborhoodHomeomorph_apply]
  exact ⟨_,hx.2,rfl⟩

/-- The computed smooth transition is precisely the composition of the
first quotient chart inverse and the second quotient chart, on their
full actual common open. -/
theorem actualRowQuotientTransition_eq_chart (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB)
    (x : ActualRowHorizontal A) (hx : x ∈ actualRowQuotientTransitionDomain a b) :
    actualRowQuotientTransition a b x =
      ((actualRowOrbitNeighborhoodHomeomorph b).symm
        ⟨((actualRowOrbitNeighborhoodHomeomorph a) ⟨x,hx.1⟩).val,
          actualRowQuotientTransition_class_mem a b x hx⟩).val :=
  (actualRowOrbitNeighborhoodHomeomorph_symm_class b (actualRowGaugeSliceParameter A dA x) hx.2).symm

/-- Actual transition values lie in precisely the reverse chart domain. -/
theorem actualRowQuotientTransition_mapsTo (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    MapsTo (actualRowQuotientTransition a b) (actualRowQuotientTransitionDomain a b)
      (actualRowQuotientTransitionDomain b a) := by
  intro x hx
  let C := actualRowGaugeSliceParameter A dA x
  let y := actualRowQuotientTransition a b x
  have hC : C ∈ actualRowSaturatedSliceNeighborhood B dB eB b := hx.2
  have h := actualRowSaturationReadout_spec b C hC
  obtain ⟨g,hg⟩ := h.2
  have hq : actualRowOrbitProject (actualRowGaugeSliceParameter B dB y) = actualRowOrbitProject C :=
    (actualRowOrbitProject_eq_iff _ _).mpr ⟨g,hg⟩
  have hp : actualRowOrbitProject C ∈ actualRowOrbitNeighborhood a :=
    (actualRowSliceQuotient a ⟨x,hx.1⟩).property
  have hpre : actualRowGaugeSliceParameter B dB y ∈ actualRowOrbitProject ⁻¹'
      actualRowOrbitNeighborhood a := by
    change actualRowOrbitProject (actualRowGaugeSliceParameter B dB y) ∈ actualRowOrbitNeighborhood a
    rwa [hq]
  rw [actualRowOrbitNeighborhood_preimage] at hpre
  exact ⟨h.1,hpre⟩

theorem actualRowQuotientTransition_reverse (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    LeftInvOn (actualRowQuotientTransition b a) (actualRowQuotientTransition a b)
      (actualRowQuotientTransitionDomain a b) := by
  intro x hx
  let C := actualRowGaugeSliceParameter A dA x
  let y := actualRowQuotientTransition a b x
  let D := actualRowGaugeSliceParameter B dB y
  have hC : C ∈ actualRowSaturatedSliceNeighborhood B dB eB b := hx.2
  have hD : D ∈ actualRowSaturatedSliceNeighborhood A dA eA a :=
    (actualRowQuotientTransition_mapsTo a b hx).2
  obtain ⟨g,hg⟩ := (actualRowSaturationReadout_spec b C hC).2
  have hg' : actualUnitaryRowMultiply g⁻¹ C = D := by
    change actualUnitaryRowMultiply g (actualRowGaugeSliceParameter B dB y) = C at hg
    rw [← hg,← actualRowMultiply_mul,inv_mul_cancel,actualUnitaryOrbit_one]
  exact actualRowSaturationReadout_eq a D hD x hx.1 g⁻¹ hg'

/-- This is a real homeomorphism of the two true open horizontal
overlap models. The two ambient coordinate maps are C∞ there. -/
def actualRowQuotientTransitionHomeomorph (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    ↥(actualRowQuotientTransitionDomain a b) ≃ₜ ↥(actualRowQuotientTransitionDomain b a) where
  toFun x := ⟨actualRowQuotientTransition a b x.val,actualRowQuotientTransition_mapsTo a b x.property⟩
  invFun y := ⟨actualRowQuotientTransition b a y.val,actualRowQuotientTransition_mapsTo b a y.property⟩
  left_inv x := Subtype.ext (actualRowQuotientTransition_reverse a b x.property)
  right_inv y := Subtype.ext (actualRowQuotientTransition_reverse b a y.property)
  continuous_toFun := (actualRowQuotientTransition_smooth a b).continuousOn.restrict.subtype_mk _
  continuous_invFun := (actualRowQuotientTransition_smooth b a).continuousOn.restrict.subtype_mk _

#print axioms actualRowQuotientTransitionDomain_quotient
#print axioms actualRowQuotientTransitionDomain_open
#print axioms actualRowQuotientTransition_smooth
#print axioms actualRowQuotientTransition_eq_chart
#print axioms actualRowQuotientTransition_mapsTo
#print axioms actualRowQuotientTransition_reverse
#print axioms actualRowQuotientTransitionHomeomorph
end CannasHarness.Smooth.HW20ActualRowQuotientTransition

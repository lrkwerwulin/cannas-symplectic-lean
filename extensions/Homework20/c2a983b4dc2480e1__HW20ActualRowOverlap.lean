import CannasHarness.HW20ActualRowSlice

/-! HW20(1): genuine smooth transitions of the actual row-zero charts,
before choosing any fixed model or making a Grassmannian smooth quotient claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowOverlap

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A B : Matrix ι κ ℂ}
  {hA : A * Aᴴ = (1 : Matrix ι ι ℂ)} {hB : B * Bᴴ = (1 : Matrix ι ι ℂ)}
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

/-- The actual physical matrix at a valid parameter, using the same ambient
inverse, not a chosen representative from a quotient. -/
def rowSliceParameter (c : ActualRowAmbientChart A hA) (u : ActualRowGramKernel A) : R :=
  c.chart.symm (u,(0 : H))

theorem rowSliceParameter_level (c : ActualRowAmbientChart A hA)
    {u : ActualRowGramKernel A} (hu : u ∈ rowSliceTarget c) :
    rowSliceParameter c u * (rowSliceParameter c u)ᴴ = (1 : S) :=
  (actualRowAmbientChart_normal_zero_iff c _).mp
    (congrArg Prod.snd (c.chart.right_inv hu))

/-- Literal common open: the original inverse matrix is in the other
ambient source, in addition to being in the first actual zero slice. -/
def actualRowOverlap (c : ActualRowAmbientChart A hA) (d : ActualRowAmbientChart B hB) :
    Set (ActualRowGramKernel A) :=
  rowSliceTarget c ∩ rowSliceParameter c ⁻¹' d.chart.source

theorem actualRowOverlap_open (c : ActualRowAmbientChart A hA) (d : ActualRowAmbientChart B hB) :
    IsOpen (actualRowOverlap c d) :=
  (actualRowZeroSlice_ambient_smooth c).continuousOn.isOpen_inter_preimage
    (rowSliceTarget_open c) d.chart.open_source

/-- Transition is evaluating the second physical kernel coordinate on the
same actual row matrix obtained from the first chart. -/
def actualRowTransition (c : ActualRowAmbientChart A hA) (_ : ActualRowAmbientChart B hB)
    (u : ActualRowGramKernel A) : ActualRowGramKernel B :=
  actualRowTangentProject B hB (rowSliceParameter c u - B)

theorem actualRowTransition_first (c : ActualRowAmbientChart A hA) (d : ActualRowAmbientChart B hB)
    (u : ActualRowGramKernel A) :
    actualRowTransition c d u = (d.chart (rowSliceParameter c u)).1 :=
  (congrArg Prod.fst (congrFun d.formula (rowSliceParameter c u))).symm

private theorem rowSliceParameter_recover (c : ActualRowAmbientChart A hA)
    (z : ActualRowZero ι κ) (hz : z.val ∈ c.chart.source) :
    rowSliceParameter c (c.chart z.val).1 = z.val := by
  have h0 := (actualRowAmbientChart_normal_zero_iff c z.val).mpr z.property
  unfold rowSliceParameter
  rw [← h0]
  exact c.chart.left_inv hz

/-- On each point of the intersection in the original literal row set,
this transition is exactly change of the two original coordinates. -/
theorem actualRowTransition_on_same_point (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) (z : ActualRowZero ι κ)
    (hc : z.val ∈ c.chart.source) :
    actualRowTransition c d (c.chart z.val).1 = (d.chart z.val).1 := by
  rw [actualRowTransition_first,rowSliceParameter_recover c z hc]

theorem actualRowOverlap_iff_other_source (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) (z : ActualRowZero ι κ)
    (hc : z.val ∈ c.chart.source) :
    (c.chart z.val).1 ∈ actualRowOverlap c d ↔ z.val ∈ d.chart.source := by
  have h0 := (actualRowAmbientChart_normal_zero_iff c z.val).mpr z.property
  have hF : (c.chart z.val).1 ∈ rowSliceTarget c := by
    change ((c.chart z.val).1,0) ∈ c.chart.target
    rw [← h0]
    exact c.chart.map_source hc
  change ((c.chart z.val).1 ∈ rowSliceTarget c ∧
    rowSliceParameter c (c.chart z.val).1 ∈ d.chart.source) ↔ _
  rw [rowSliceParameter_recover c z hc]
  exact ⟨And.right, fun hd ↦ ⟨hF,hd⟩⟩

private theorem actualRowTransition_pair (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) {u : ActualRowGramKernel A}
    (hu : u ∈ actualRowOverlap c d) :
    d.chart (rowSliceParameter c u) = (actualRowTransition c d u,0) :=
  Prod.ext (actualRowTransition_first c d u).symm
    ((actualRowAmbientChart_normal_zero_iff d _).mpr (rowSliceParameter_level c hu.1))

theorem actualRowTransition_same_matrix (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) {u : ActualRowGramKernel A}
    (hu : u ∈ actualRowOverlap c d) :
    rowSliceParameter d (actualRowTransition c d u) = rowSliceParameter c u := by
  change d.chart.symm (actualRowTransition c d u,0) = rowSliceParameter c u
  rw [← actualRowTransition_pair c d hu]
  exact d.chart.left_inv hu.2

theorem actualRowTransition_maps (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) :
    MapsTo (actualRowTransition c d) (actualRowOverlap c d) (actualRowOverlap d c) := by
  intro u hu
  refine ⟨?_,?_⟩
  · change (actualRowTransition c d u,0) ∈ d.chart.target
    rw [← actualRowTransition_pair c d hu]
    exact d.chart.map_source hu.2
  · change rowSliceParameter d (actualRowTransition c d u) ∈ c.chart.source
    rw [actualRowTransition_same_matrix c d hu]
    exact c.chart.map_target hu.1

theorem actualRowTransition_reverse (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) {u : ActualRowGramKernel A}
    (hu : u ∈ actualRowOverlap c d) :
    actualRowTransition d c (actualRowTransition c d u) = u := by
  rw [actualRowTransition_first,actualRowTransition_same_matrix c d hu]
  exact congrArg Prod.fst (c.chart.right_inv hu.1)

theorem actualRowTransition_smooth (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) :
    ContDiffOn ℝ ∞ (actualRowTransition c d) (actualRowOverlap c d) := by
  have h : ContDiff ℝ ∞ (fun X : R ↦ actualRowTangentProject B hB (X-B)) :=
    (actualRowTangentProject B hB).contDiff.comp
      ((contDiff_id : ContDiff ℝ ∞ (id : R → R)).sub contDiff_const)
  exact h.comp_contDiffOn ((actualRowZeroSlice_ambient_smooth c).mono inter_subset_left)

/-- Homeomorphism on the genuine overlapping opens, with the original
coordinate formula in each direction and literal preservation of the row. -/
def actualRowTransitionHomeomorph (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) :
    ↥(actualRowOverlap c d) ≃ₜ ↥(actualRowOverlap d c) where
  toFun u := ⟨actualRowTransition c d u.val,actualRowTransition_maps c d u.property⟩
  invFun u := ⟨actualRowTransition d c u.val,actualRowTransition_maps d c u.property⟩
  left_inv u := Subtype.ext (actualRowTransition_reverse c d u.property)
  right_inv u := Subtype.ext (actualRowTransition_reverse d c u.property)
  continuous_toFun :=
    (actualRowTransition_smooth c d).continuousOn.restrict.subtype_mk _
  continuous_invFun :=
    (actualRowTransition_smooth d c).continuousOn.restrict.subtype_mk _

#print axioms actualRowOverlap_open
#print axioms actualRowTransition_on_same_point
#print axioms actualRowOverlap_iff_other_source
#print axioms actualRowTransition_same_matrix
#print axioms actualRowTransition_maps
#print axioms actualRowTransition_reverse
#print axioms actualRowTransition_smooth
#print axioms actualRowTransitionHomeomorph
end CannasHarness.Smooth.HW20ActualRowOverlap

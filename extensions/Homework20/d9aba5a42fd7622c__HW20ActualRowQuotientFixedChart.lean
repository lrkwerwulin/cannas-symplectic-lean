import CannasHarness.HW20ActualRowHorizontalModel
import CannasHarness.HW20ActualRowQuotientTransition
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! HW20(1), fixed-model charts on the actual stock orbit quotient.
The row, action, inherited quotient topology and exact physical local
sections are unchanged. Only fixed per-center continuous linear coordinate
changes are made; no smooth choice of the kernel basis is required. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section
open Function Set Topology TopologicalSpace
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientFixedChart

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowTransverse
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientTransition
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowHorizontalModel

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
variable {A B : ActualRowZero ι κ}
  {dA : ActualRowGaugeCoordinateChart A} {dB : ActualRowGaugeCoordinateChart B}
  {eA : ActualRowActionSliceCoordinateChart A dA} {eB : ActualRowActionSliceCoordinateChart B dB}

/-- The actual physical center belongs to its actual open orbit chart. -/
theorem actualRowOrbitNeighborhood_center (w : ActualRowSaturatedSliceWindow A dA eA) :
    actualRowOrbitProject A ∈ actualRowOrbitNeighborhood w :=
  ⟨A,actualRowSaturatedSliceNeighborhood_center A dA eA w,rfl⟩

private def quotientOpen (w : ActualRowSaturatedSliceWindow A dA eA) : Opens Q :=
  ⟨actualRowOrbitNeighborhood w,actualRowOrbitNeighborhood_open w⟩

private def horizontalOpen (w : ActualRowSaturatedSliceWindow A dA eA) :
    Opens (ActualRowHorizontal A) :=
  ⟨w.horizontal,w.open_horizontal⟩

private theorem quotientOpen_nonempty (w : ActualRowSaturatedSliceWindow A dA eA) :
    Nonempty (quotientOpen w) :=
  ⟨⟨actualRowOrbitProject A,actualRowOrbitNeighborhood_center w⟩⟩

private theorem horizontalOpen_nonempty (w : ActualRowSaturatedSliceWindow A dA eA) :
    Nonempty (horizontalOpen w) :=
  ⟨⟨0,w.zero_horizontal⟩⟩

private def quotientInclusion (w : ActualRowSaturatedSliceWindow A dA eA) :
    OpenPartialHomeomorph ↥(actualRowOrbitNeighborhood w) Q :=
  (quotientOpen w).openPartialHomeomorphSubtypeCoe (quotientOpen_nonempty w)

private def horizontalInclusion (w : ActualRowSaturatedSliceWindow A dA eA) :
    OpenPartialHomeomorph ↥w.horizontal (ActualRowHorizontal A) :=
  (horizontalOpen w).openPartialHomeomorphSubtypeCoe (horizontalOpen_nonempty w)

private theorem quotientInclusion_target (w : ActualRowSaturatedSliceWindow A dA eA) :
    (quotientInclusion w).target = actualRowOrbitNeighborhood w :=
  (quotientOpen w).openPartialHomeomorphSubtypeCoe_target (quotientOpen_nonempty w)

private theorem horizontalInclusion_target (w : ActualRowSaturatedSliceWindow A dA eA) :
    (horizontalInclusion w).target = w.horizontal :=
  (horizontalOpen w).openPartialHomeomorphSubtypeCoe_target (horizontalOpen_nonempty w)

private theorem quotientInclusion_symm_apply (w : ActualRowSaturatedSliceWindow A dA eA)
    (q : Q) (hq : q ∈ actualRowOrbitNeighborhood w) :
    (quotientInclusion w).symm q = ⟨q,hq⟩ := by
  have h := (quotientInclusion w).left_inv (Set.mem_univ (⟨q,hq⟩ : ↥(actualRowOrbitNeighborhood w)))
  exact h

private theorem horizontalInclusion_symm_apply (w : ActualRowSaturatedSliceWindow A dA eA)
    (x : ActualRowHorizontal A) (hx : x ∈ w.horizontal) :
    (horizontalInclusion w).symm x = ⟨x,hx⟩ := by
  have h := (horizontalInclusion w).left_inv (Set.mem_univ (⟨x,hx⟩ : ↥w.horizontal))
  exact h

private def rawChart (w : ActualRowSaturatedSliceWindow A dA eA) :
    OpenPartialHomeomorph Q (ActualRowHorizontal A) :=
  ((quotientInclusion w).symm.trans
    (actualRowOrbitNeighborhoodHomeomorph w).symm.toOpenPartialHomeomorph).trans
    (horizontalInclusion w)

private theorem rawChart_source (w : ActualRowSaturatedSliceWindow A dA eA) :
    (rawChart w).source = actualRowOrbitNeighborhood w := by
  unfold rawChart
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.trans_source]
  change (quotientInclusion w).target ∩ (quotientInclusion w).symm ⁻¹' univ ∩
    _ ⁻¹' univ = _
  rw [preimage_univ,inter_univ,preimage_univ,inter_univ,quotientInclusion_target]

private theorem rawChart_target (w : ActualRowSaturatedSliceWindow A dA eA) :
    (rawChart w).target = w.horizontal := by
  unfold rawChart
  rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.trans_target]
  change (horizontalInclusion w).target ∩ (horizontalInclusion w).symm ⁻¹'
    (univ ∩ _ ⁻¹' univ) = _
  rw [preimage_univ,inter_univ,preimage_univ,inter_univ,horizontalInclusion_target]

/-- Original orbit window chart in the proven common real matrix model. -/
def actualRowQuotientFixedChart (w : ActualRowSaturatedSliceWindow A dA eA) :
    OpenPartialHomeomorph Q E :=
  (rawChart w).trans (actualNativeRowHorizontalEquiv A).toHomeomorph.toOpenPartialHomeomorph

theorem actualRowQuotientFixedChart_source (w : ActualRowSaturatedSliceWindow A dA eA) :
    (actualRowQuotientFixedChart w).source = actualRowOrbitNeighborhood w := by
  rw [actualRowQuotientFixedChart,OpenPartialHomeomorph.trans_source]
  change (rawChart w).source ∩ (rawChart w) ⁻¹' univ = _
  rw [preimage_univ,inter_univ,rawChart_source]

theorem actualRowQuotientFixedChart_target (w : ActualRowSaturatedSliceWindow A dA eA) :
    (actualRowQuotientFixedChart w).target =
      (actualNativeRowHorizontalEquiv A).symm ⁻¹' w.horizontal := by
  rw [actualRowQuotientFixedChart,OpenPartialHomeomorph.trans_target]
  change univ ∩ (actualNativeRowHorizontalEquiv A).symm ⁻¹' (rawChart w).target = _
  rw [univ_inter,rawChart_target]

theorem actualRowQuotientFixedChart_apply (w : ActualRowSaturatedSliceWindow A dA eA)
    (q : Q) (hq : q ∈ actualRowOrbitNeighborhood w) :
    actualRowQuotientFixedChart w q =
      actualNativeRowHorizontalEquiv A
        ((actualRowOrbitNeighborhoodHomeomorph w).symm ⟨q,hq⟩).val := by
  change actualNativeRowHorizontalEquiv A
    ((actualRowOrbitNeighborhoodHomeomorph w).symm ((quotientInclusion w).symm q)).val = _
  rw [quotientInclusion_symm_apply w q hq]

theorem actualRowQuotientFixedChart_symm_apply (w : ActualRowSaturatedSliceWindow A dA eA)
    (u : E) (hu : (actualNativeRowHorizontalEquiv A).symm u ∈ w.horizontal) :
    (actualRowQuotientFixedChart w).symm u =
      ((actualRowOrbitNeighborhoodHomeomorph w) ⟨(actualNativeRowHorizontalEquiv A).symm u,hu⟩).val := by
  change ((actualRowOrbitNeighborhoodHomeomorph w)
    ((horizontalInclusion w).symm ((actualNativeRowHorizontalEquiv A).symm u))).val = _
  rw [horizontalInclusion_symm_apply w _ hu]

theorem actualRowQuotientFixedChart_symm_project (w : ActualRowSaturatedSliceWindow A dA eA)
    (u : E) (hu : (actualNativeRowHorizontalEquiv A).symm u ∈ w.horizontal) :
    (actualRowQuotientFixedChart w).symm u =
      actualRowOrbitProject (actualRowGaugeSliceParameter A dA ((actualNativeRowHorizontalEquiv A).symm u)) := by
  rw [actualRowQuotientFixedChart_symm_apply w u hu,actualRowOrbitNeighborhoodHomeomorph_apply]

/-- Genuine full overlap is the exact preimage of the physical overlap
under the first center's inverse fixed linear coordinate change. -/
theorem actualRowQuotientFixedChart_transition_source
    (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    ((actualRowQuotientFixedChart a).symm.trans (actualRowQuotientFixedChart b)).source =
      (actualNativeRowHorizontalEquiv A).symm ⁻¹' actualRowQuotientTransitionDomain a b := by
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    actualRowQuotientFixedChart_target,actualRowQuotientFixedChart_source,
    actualRowQuotientTransitionDomain_quotient a b]
  ext u
  change (((actualNativeRowHorizontalEquiv A).symm u ∈ a.horizontal) ∧
    ((actualRowQuotientFixedChart a).symm u ∈ actualRowOrbitNeighborhood b)) ↔
    (((actualNativeRowHorizontalEquiv A).symm u ∈ a.horizontal) ∧
    (actualRowOrbitProject (actualRowGaugeSliceParameter A dA ((actualNativeRowHorizontalEquiv A).symm u))
      ∈ actualRowOrbitNeighborhood b))
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨hu,actualRowQuotientFixedChart_symm_project a u hu ▸ h⟩
  · rintro ⟨hu,h⟩
    exact ⟨hu,(actualRowQuotientFixedChart_symm_project a u hu).symm ▸ h⟩

/-- The transition on the whole genuine overlap is literally the native
horizontal readout conjugated by two proven fixed linear maps. -/
theorem actualRowQuotientFixedChart_transition_apply
    (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) (u : E)
    (hu : (actualNativeRowHorizontalEquiv A).symm u ∈ actualRowQuotientTransitionDomain a b) :
    ((actualRowQuotientFixedChart a).symm.trans (actualRowQuotientFixedChart b)) u =
      actualNativeRowHorizontalEquiv B
        (actualRowQuotientTransition a b ((actualNativeRowHorizontalEquiv A).symm u)) := by
  have hq := actualRowQuotientTransition_class_mem a b _ hu
  rw [OpenPartialHomeomorph.trans_apply,actualRowQuotientFixedChart_symm_apply a u hu.1,
    actualRowQuotientFixedChart_apply b _ hq,actualRowQuotientTransition_eq_chart a b _ hu]

theorem actualRowQuotientFixedChart_transition_smooth
    (a : ActualRowSaturatedSliceWindow A dA eA)
    (b : ActualRowSaturatedSliceWindow B dB eB) :
    ContDiffOn ℝ ∞ ((actualRowQuotientFixedChart a).symm.trans (actualRowQuotientFixedChart b))
      ((actualRowQuotientFixedChart a).symm.trans (actualRowQuotientFixedChart b)).source := by
  rw [actualRowQuotientFixedChart_transition_source a b]
  have h := (actualRowQuotientTransition_smooth a b).comp
    (actualNativeRowHorizontalEquiv A).symm.contDiff.contDiffOn
    (fun (_ : E) hu ↦ hu)
  refine ((actualNativeRowHorizontalEquiv B).contDiff.comp_contDiffOn h).congr ?_
  intro u hu
  exact actualRowQuotientFixedChart_transition_apply a b u hu

#print axioms actualRowOrbitNeighborhood_center
#print axioms actualRowQuotientFixedChart
#print axioms actualRowQuotientFixedChart_source
#print axioms actualRowQuotientFixedChart_target
#print axioms actualRowQuotientFixedChart_apply
#print axioms actualRowQuotientFixedChart_symm_apply
#print axioms actualRowQuotientFixedChart_symm_project
#print axioms actualRowQuotientFixedChart_transition_source
#print axioms actualRowQuotientFixedChart_transition_apply
#print axioms actualRowQuotientFixedChart_transition_smooth
end CannasHarness.Smooth.HW20ActualRowQuotientFixedChart

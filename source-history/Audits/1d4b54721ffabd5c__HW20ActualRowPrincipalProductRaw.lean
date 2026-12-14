import CannasHarness.HW20ActualRowPrincipalProduct

/-! Independent literal audit of the whole group coordinate and of the
inverse actual physical frame, on the unchanged orbit quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold

namespace CannasHarness.Smooth.HW20ActualRowPrincipalProductRaw

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualUnitaryRows
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart
open CannasHarness.Smooth.HW20ActualRowQuotientSplit
open CannasHarness.Smooth.HW20ActualRowPrincipalProduct

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Z" => ActualRowZero ι κ
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "π₀" => (actualRowOrbitProject : Z → Q)
variable {A : ActualRowZero ι κ} {d : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) A}
  {e : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) A d}

theorem literal_whole_group_chart (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e) (B : Z)
    (hB : π₀ B ∈ (actualRowQuotientFixedChart w).source) :
    (actualRowPrincipalTrivialization w B).1 = π₀ B ∧
    (actualRowPrincipalTrivialization w B).2.val =
      B.val * (actualRowQuotientLocalSection w (π₀ B)).valᴴ :=
  ⟨rfl,actualRowPrincipalPhase_val w B hB⟩

theorem literal_reconstruction_original_frame (w : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) A d e)
    (q : Q) (g : G) (hq : q ∈ (actualRowQuotientFixedChart w).source) :
    ((actualRowPrincipalTrivialization w).toOpenPartialHomeomorph.symm (q,g)).val =
        g.val * (actualRowQuotientLocalSection w q).val ∧
    actualRowPrincipalTrivialization w
      ((actualRowPrincipalTrivialization w).toOpenPartialHomeomorph.symm (q,g)) = (q,g) :=
  ⟨rfl,actualRowPrincipalReconstruct_rightInv w (q,g) hq⟩

#print axioms literal_whole_group_chart
#print axioms literal_reconstruction_original_frame
end CannasHarness.Smooth.HW20ActualRowPrincipalProductRaw

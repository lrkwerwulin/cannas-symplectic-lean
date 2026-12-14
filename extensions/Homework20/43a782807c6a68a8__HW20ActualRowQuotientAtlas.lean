import CannasHarness.HW20ActualRowQuotientFixedChart
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! Native C∞ atlas on the literal stock row orbit quotient for HW20(1).
Every covering chart is an actual physical orbit window expressed in the
verified common matrix model. The topology is the original quotient
topology. No assertion about symplectic descent or a second carrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

noncomputable section
open Set Function Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowQuotientAtlas

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowQuotientFixedChart

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ
local notation "Z" => ActualRowZero ι κ
local notation "E" => Matrix ι (ActualRowComplementIndex ι κ) ℂ

/-- Every member of this family is an actual earlier chart at a literal
row-level point, not merely a topological chart of a substitute type. -/
abbrev ActualRowOrbitChartSpec (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :=
  Σ A : ActualRowZero ι κ, Σ d : ActualRowGaugeCoordinateChart A,
    Σ e : ActualRowActionSliceCoordinateChart A d, ActualRowSaturatedSliceWindow A d e

def actualRowOrbitChartFamily (c : ActualRowOrbitChartSpec ι κ) : OpenPartialHomeomorph Q E :=
  actualRowQuotientFixedChart c.2.2.2

theorem actualRowOrbitChart_cover (q : Q) :
    ∃ c : ActualRowOrbitChartSpec ι κ, q ∈ (actualRowOrbitChartFamily c).source := by
  obtain ⟨A,hA⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  refine ⟨⟨A,d,e,w⟩,?_⟩
  change q ∈ (actualRowQuotientFixedChart w).source
  rw [actualRowQuotientFixedChart_source,← hA]
  exact actualRowOrbitNeighborhood_center w

/-- The only choice here selects one genuine quotient window containing
the given quotient point. The atlas retains all genuine windows. -/
def actualRowOrbitChooseChart (q : Q) : ActualRowOrbitChartSpec ι κ :=
  Classical.choose (actualRowOrbitChart_cover q)

theorem actualRowOrbitChooseChart_source (q : Q) :
    q ∈ (actualRowOrbitChartFamily (actualRowOrbitChooseChart q)).source :=
  Classical.choose_spec (actualRowOrbitChart_cover q)

/-- The actual quotient topology, with all true physical quotient
charts in the common finite-dimensional complex-matrix model over ℝ. -/
@[reducible] def actualRowOrbitChartedSpace (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] :
    ChartedSpace (Matrix ι (ActualRowComplementIndex ι κ) ℂ) (ActualRowOrbitQuotient ι κ) where
  atlas := range actualRowOrbitChartFamily
  chartAt q := actualRowOrbitChartFamily (actualRowOrbitChooseChart q)
  mem_chart_source := actualRowOrbitChooseChart_source
  chart_mem_atlas q := mem_range_self (actualRowOrbitChooseChart q)

/-- Actual smooth manifold structure on that same stock orbit quotient.
No extra separation property or symplectic structure is asserted. -/
theorem actualRowOrbit_isManifold (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] :
    letI := actualRowOrbitChartedSpace ι κ
    IsManifold (𝓘(ℝ,Matrix ι (ActualRowComplementIndex ι κ) ℂ)) ∞ (ActualRowOrbitQuotient ι κ) := by
  letI := actualRowOrbitChartedSpace ι κ
  apply isManifold_of_contDiffOn (𝓘(ℝ,Matrix ι (ActualRowComplementIndex ι κ) ℂ)) ∞
    (ActualRowOrbitQuotient ι κ)
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ,actualRowOrbitChartFamily]
    using actualRowQuotientFixedChart_transition_smooth a.2.2.2 b.2.2.2

#print axioms actualRowOrbitChart_cover
#print axioms actualRowOrbitChooseChart_source
#print axioms actualRowOrbitChartedSpace
#print axioms actualRowOrbit_isManifold
end CannasHarness.Smooth.HW20ActualRowQuotientAtlas

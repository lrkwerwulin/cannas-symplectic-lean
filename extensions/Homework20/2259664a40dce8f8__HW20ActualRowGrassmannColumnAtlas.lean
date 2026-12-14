import CannasHarness.HW20ActualRowGrassmannGraphOverlapAnalytic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Stock complex-analytic atlas on the same actual HW20(1) orbit
quotient. The chosen convention is the literal adjoint column graph
of range(Aᴴ), not the conjugate row coordinate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

noncomputable section
open Function Set Topology
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff

namespace CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowGaugeSlice
open CannasHarness.Smooth.HW20ActualRowActionSliceProduct
open CannasHarness.Smooth.HW20ActualRowSaturatedSlice
open CannasHarness.Smooth.HW20ActualRowQuotientChart
open CannasHarness.Smooth.HW20ActualRowComplement
open CannasHarness.Smooth.HW20ActualRowGrassmannGraph
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphInverse
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphLocalChart
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlap
open CannasHarness.Smooth.HW20ActualRowGrassmannGraphOverlapAnalytic

abbrev ActualRowGraphColumnModel (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  Matrix (ActualRowComplementIndex ι κ) ι ℂ

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
local notation "W" => Matrix ι (ActualRowComplementIndex ι κ) ℂ
local notation "V" => ActualRowGraphColumnModel ι κ

/-- The adjoint coordinate switch is a homeomorphism; it is not
asserted holomorphic as a change from the row convention. -/
def actualRowGraphAdjointHomeomorph (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Matrix ι (ActualRowComplementIndex ι κ) ℂ ≃ₜ ActualRowGraphColumnModel ι κ where
  toFun X := Xᴴ
  invFun X := Xᴴ
  left_inv := Matrix.conjTranspose_conjTranspose
  right_inv := Matrix.conjTranspose_conjTranspose
  continuous_toFun := continuous_id.matrix_conjTranspose
  continuous_invFun := continuous_id.matrix_conjTranspose

variable [DecidableEq ι]
local notation "Q" => ActualRowOrbitQuotient ι κ

/-- Every chart is one of the verified physical graph charts, with
all its genuine choices; no new domain or topology is assigned. -/
structure ActualRowColumnAtlasSpec (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  center : ActualRowZero ι κ
  gauge : ActualRowGaugeCoordinateChart (ι := ι) (κ := κ) center
  product : ActualRowActionSliceCoordinateChart (ι := ι) (κ := κ) center gauge
  window : ActualRowSaturatedSliceWindow (ι := ι) (κ := κ) center gauge product
  graph : ActualRowGraphCoordinateInverse (ι := ι) (κ := κ) window

def actualRowColumnGraphChart (s : ActualRowColumnAtlasSpec ι κ) :
    OpenPartialHomeomorph Q V :=
  (actualRowGrassmannLocalGraphChart s.graph).transHomeomorph
    (actualRowGraphAdjointHomeomorph ι κ)

theorem actualRowColumnGraphChart_source (s : ActualRowColumnAtlasSpec ι κ) :
    (actualRowColumnGraphChart s).source = (actualRowGrassmannLocalGraphChart s.graph).source := rfl

theorem actualRowColumnGraphChart_target (s : ActualRowColumnAtlasSpec ι κ) :
    (actualRowColumnGraphChart s).target =
      (fun L : V ↦ Lᴴ) ⁻¹' (actualRowGrassmannLocalGraphChart s.graph).target := rfl

theorem actualRowColumnGraphChart_apply (s : ActualRowColumnAtlasSpec ι κ)
    (q : Q) (hq : q ∈ (actualRowColumnGraphChart s).source) :
    actualRowColumnGraphChart s q =
      (actualRowGraphOrbitParameter s.center ⟨q,actualRowGrassmannLocalGraphChart_source_subset s.graph hq⟩)ᴴ := by
  change (actualRowGrassmannLocalGraphChart s.graph q)ᴴ = _
  exact congrArg Matrix.conjTranspose (actualRowGrassmannLocalGraphChart_apply s.graph q hq)

theorem actualRowColumnGraphTransition_source (s t : ActualRowColumnAtlasSpec ι κ) :
    ((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)).source =
      actualColumnLocalGraphOverlapDomain s.graph t.graph := by
  ext L
  change Lᴴ ∈ (actualRowLocalGraphOverlap s.graph t.graph).source ↔
    Lᴴ ∈ actualRowLocalGraphOverlapDomain s.graph t.graph
  rw [actualRowLocalGraphOverlap_source]

theorem actualRowColumnGraphTransition_apply (s t : ActualRowColumnAtlasSpec ι κ) (L : V) :
    ((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)) L =
      actualColumnLocalGraphOverlap s.graph t.graph L := rfl

theorem actualRowColumnGraphTransition_complex (s t : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℂ ω (((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)) : V → V)
      ((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)).source := by
  rw [actualRowColumnGraphTransition_source]
  exact (actualColumnLocalGraphOverlap_analytic s.graph t.graph).contDiffOn_of_completeSpace

theorem actualRowColumnGraphTransition_real (s t : ActualRowColumnAtlasSpec ι κ) :
    ContDiffOn ℝ ∞ (((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)) : V → V)
      ((actualRowColumnGraphChart s).symm.trans (actualRowColumnGraphChart t)).source := by
  rw [actualRowColumnGraphTransition_source]
  exact (actualColumnLocalGraphOverlap_realAnalytic s.graph t.graph).contDiffOn_of_completeSpace

theorem actualRowColumnGraphChart_covers (q : Q) :
    ∃ s : ActualRowColumnAtlasSpec ι κ, q ∈ (actualRowColumnGraphChart s).source := by
  obtain ⟨A,rfl⟩ := (actualRowOrbitProject_isQuotientMap (ι := ι) (κ := κ)).surjective q
  obtain ⟨d⟩ := actualRowGaugeCoordinateChart_nonempty A
  obtain ⟨e⟩ := actualRowActionSliceCoordinateChart_nonempty A d
  obtain ⟨w⟩ := actualRowSaturatedSliceWindow_nonempty A d e
  obtain ⟨v⟩ := actualRowGraphCoordinateInverse_nonempty w
  exact ⟨⟨A,d,e,w,v⟩,(actualRowGrassmannLocalGraphChart_center v).1⟩

/-- Stock charted space on the same inherited original orbit topology. -/
@[reducible] def actualRowColumnChartedSpace (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    ChartedSpace (ActualRowGraphColumnModel ι κ) (ActualRowOrbitQuotient ι κ) where
  atlas := Set.range (actualRowColumnGraphChart (ι := ι) (κ := κ))
  chartAt q := actualRowColumnGraphChart (Classical.choose (actualRowColumnGraphChart_covers q))
  mem_chart_source q := Classical.choose_spec (actualRowColumnGraphChart_covers q)
  chart_mem_atlas q := Set.mem_range_self (Classical.choose (actualRowColumnGraphChart_covers q))

/-- Actual complex structure for the column, and hence literal graph
of the adjoint range. This declares no separate Grassmann carrier. -/
theorem actualRowColumnComplex_isManifold (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    letI := actualRowColumnChartedSpace ι κ
    IsManifold (𝓘(ℂ,ActualRowGraphColumnModel ι κ)) ω (ActualRowOrbitQuotient ι κ) := by
  letI := actualRowColumnChartedSpace ι κ
  apply isManifold_of_contDiffOn (𝓘(ℂ,ActualRowGraphColumnModel ι κ)) ω (ActualRowOrbitQuotient ι κ)
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ]
    using actualRowColumnGraphTransition_complex a b

/-- The very same charted space, read over ℝ; not a transported or
redefined quotient topology. -/
theorem actualRowColumnReal_isManifold (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    letI := actualRowColumnChartedSpace ι κ
    IsManifold (𝓘(ℝ,ActualRowGraphColumnModel ι κ)) ∞ (ActualRowOrbitQuotient ι κ) := by
  letI := actualRowColumnChartedSpace ι κ
  apply isManifold_of_contDiffOn (𝓘(ℝ,ActualRowGraphColumnModel ι κ)) ∞ (ActualRowOrbitQuotient ι κ)
  rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ]
    using actualRowColumnGraphTransition_real a b

#print axioms actualRowGraphAdjointHomeomorph
#print axioms actualRowColumnGraphChart_apply
#print axioms actualRowColumnGraphTransition_source
#print axioms actualRowColumnGraphTransition_apply
#print axioms actualRowColumnGraphTransition_complex
#print axioms actualRowColumnGraphTransition_real
#print axioms actualRowColumnGraphChart_covers
#print axioms actualRowColumnChartedSpace
#print axioms actualRowColumnComplex_isManifold
#print axioms actualRowColumnReal_isManifold
end CannasHarness.Smooth.HW20ActualRowGrassmannColumnAtlas

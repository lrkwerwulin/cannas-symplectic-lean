import CannasHarness.HW20ActualRowInitial
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! HW20(1), printed p.168: the genuine left multiplication on the
original rectangular zero level is jointly smooth. The source really is
Mathlib's unitary matrix carrier, identified without changing matrices
with the already constructed square instance of the original row atlas.
We do not claim any smooth quotient or compare the archived exponential
atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

noncomputable section

open Function Set Topology IsManifold
open scoped Matrix Matrix.Norms.Elementwise ContDiff Manifold

namespace CannasHarness.Smooth.HW20ActualUnitaryRows

open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas
open CannasHarness.Smooth.HW20ActualRowInitial

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "G" => (Matrix.unitaryGroup ι ℂ)
local notation "Sq" => ActualRowZero ι ι
local notation "Z" => ActualRowZero ι κ
local notation "S" => Matrix ι ι ℂ
local notation "R" => Matrix ι κ ℂ
local notation "N" => ActualRowFixedModel ι ι
local notation "M" => ActualRowFixedModel ι κ
local notation "IN" => 𝓘(ℝ,N)
local notation "IM" => 𝓘(ℝ,M)
local notation "IS" => 𝓘(ℝ,S)
local notation "IR" => 𝓘(ℝ,R)

theorem actualUnitarySquare_carrier :
    (↑(Matrix.unitaryGroup ι ℂ) : Set S) = {U : S | U * Uᴴ = (1 : S)} := by
  ext U
  change U ∈ Matrix.unitaryGroup ι ℂ ↔ U * Uᴴ = (1 : S)
  rw [Matrix.mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose]

/-- Identity of actual matrices, with their preexisting subtype topologies. -/
def actualUnitarySquare : G ≃ₜ Sq := Homeomorph.setCongr (actualUnitarySquare_carrier (ι := ι))

@[simp] theorem actualUnitarySquare_val (u : G) : (actualUnitarySquare u).val = u.val := rfl

@[simp] theorem actualUnitarySquare_symm_val (u : Sq) :
    (actualUnitarySquare.symm u).val = u.val := rfl

/-- The stock unitary carrier uses exactly the existing square Gram chart. -/
def actualUnitaryGramChart (C : OpenPartialHomeomorph Sq N) : OpenPartialHomeomorph G N :=
  actualUnitarySquare.transOpenPartialHomeomorph C

theorem actualUnitaryGramChart_transition (C D : OpenPartialHomeomorph Sq N) :
    (actualUnitaryGramChart C).symm.trans (actualUnitaryGramChart D) = C.symm.trans D := by
  simp only [actualUnitaryGramChart,Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.trans_assoc]
  rw [← OpenPartialHomeomorph.trans_assoc actualUnitarySquare.toOpenPartialHomeomorph.symm,
    ← Homeomorph.symm_toOpenPartialHomeomorph,← Homeomorph.trans_toOpenPartialHomeomorph,
    Homeomorph.symm_trans_self,Homeomorph.refl_toOpenPartialHomeomorph,
    OpenPartialHomeomorph.refl_trans]

local instance squareRowCharted : ChartedSpace N Sq := actualRowLevelChartedSpace ι ι

/-- On the unchanged stock subtype and its inherited topology, use only
the square Gram charts rather than independent chart choices. -/
@[reducible] def actualUnitaryGramChartedSpace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ChartedSpace (ActualRowFixedModel ι ι) (Matrix.unitaryGroup ι ℂ) where
  atlas := actualUnitaryGramChart '' atlas (ActualRowFixedModel ι ι) (ActualRowZero ι ι)
  chartAt u := actualUnitaryGramChart (chartAt (ActualRowFixedModel ι ι) (actualUnitarySquare u))
  mem_chart_source u := mem_chart_source (ActualRowFixedModel ι ι) (actualUnitarySquare u)
  chart_mem_atlas u := ⟨_,chart_mem_atlas _ (actualUnitarySquare u),rfl⟩

local instance unitaryCharted : ChartedSpace N G := actualUnitaryGramChartedSpace ι

theorem actualUnitaryGram_isManifold : IsManifold IN ∞ G := by
  apply isManifold_of_contDiffOn IN ∞ G
  intro C D hC hD
  change C ∈ actualUnitaryGramChart '' atlas N Sq at hC
  change D ∈ actualUnitaryGramChart '' atlas N Sq at hD
  obtain ⟨C,hC,rfl⟩ := hC
  obtain ⟨D,hD,rfl⟩ := hD
  change C ∈ range actualRowChartFamily at hC
  change D ∈ range actualRowChartFamily at hD
  obtain ⟨a,rfl⟩ := hC
  obtain ⟨b,rfl⟩ := hD
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,id_comp,comp_id,
    ModelWithCorners.range_eq_univ,range_id,preimage_id,inter_univ,
    actualUnitaryGramChart_transition,actualRowChartFamily]
    using actualRowFixedChart_transition_smooth a.2 b.2

/-- The old and new notation denote precisely the same smoothly charted
square row matrices, as verified in the actual full chart sources. -/
theorem actualUnitarySquare_smooth : ContMDiff IN IN ∞ (actualUnitarySquare : G → Sq) := by
  letI := actualUnitaryGram_isManifold (ι := ι)
  letI := actualRowLevel_isManifold ι ι
  intro u
  let z := actualUnitarySquare u
  let C := chartAt N z
  let D := actualUnitaryGramChart C
  have hz : z ∈ C.source := mem_chart_source N z
  have hu : u ∈ D.source := hz
  have hC : C ∈ maximalAtlas IN ∞ Sq := chart_mem_maximalAtlas z
  have hD : D ∈ maximalAtlas IN ∞ G := by
    change chartAt N u ∈ _
    exact chart_mem_maximalAtlas u
  have h₁ : ContMDiffAt IN IN ∞ D u := contMDiffAt_of_mem_maximalAtlas hD hu
  have h₂ : ContMDiffAt IN IN ∞ C.symm (D u) :=
    contMDiffAt_symm_of_mem_maximalAtlas hC (C.map_source hz)
  apply (h₂.comp u h₁).congr_of_eventuallyEq
  filter_upwards [D.open_source.mem_nhds hu] with v hv
  exact (C.left_inv (show actualUnitarySquare v ∈ C.source from hv)).symm

theorem actualUnitaryMatrix_inclusion_smooth : ContMDiff IN IS ∞ (Subtype.val : G → S) :=
  (actualRowLevel_inclusion_smooth ι ι).comp actualUnitarySquare_smooth

/-- The literal original left action restricts to the actual row level. -/
def actualUnitaryRowMultiply (u : G) (A : Z) : Z :=
  ⟨u.val * A.val,by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A.val,A.property,Matrix.one_mul]
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp u.property)⟩

theorem actualUnitaryRowMultiply_val (u : G) (A : Z) :
    (actualUnitaryRowMultiply u A).val = u.val * A.val := rfl

omit [DecidableEq ι] in
/-- Entrywise finite sums prove smoothness of ordinary rectangular
ambient multiplication, without an operator-norm or linearization axiom. -/
theorem actualAmbientLeftRowMultiply_smooth :
    ContDiff ℝ ∞ (fun p : S × R ↦ p.1 * p.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  apply ContDiff.sum
  intro a _
  exact ((contDiff_apply_apply ℝ ℂ i a).comp contDiff_fst).mul
    ((contDiff_apply_apply ℝ ℂ a j).comp contDiff_snd)

local instance rectRowCharted : ChartedSpace M Z := actualRowLevelChartedSpace ι κ

/-- Joint intrinsic C∞ of the actual U(k)×row-level action, not just
smoothness for a fixed unitary matrix or on an ambient extension. -/
theorem actualUnitaryRowMultiply_smooth :
    ContMDiff (ModelWithCorners.prod IN IM) IM ∞ (fun p : G × Z ↦ actualUnitaryRowMultiply p.1 p.2) := by
  apply actualRowLevel_contMDiff_of_ambient (ModelWithCorners.prod IN IM)
  have h₁ : ContMDiff (ModelWithCorners.prod IN IM) IS ∞ (fun p : G × Z ↦ p.1.val) :=
    actualUnitaryMatrix_inclusion_smooth.comp contMDiff_fst
  have h₂ : ContMDiff (ModelWithCorners.prod IN IM) IR ∞ (fun p : G × Z ↦ p.2.val) :=
    (actualRowLevel_inclusion_smooth ι κ).comp contMDiff_snd
  exact (actualAmbientLeftRowMultiply_smooth.contMDiff).comp (h₁.prodMk_space h₂)

#print axioms actualUnitarySquare_carrier
#print axioms actualUnitaryGramChart_transition
#print axioms actualUnitaryGram_isManifold
#print axioms actualUnitarySquare_smooth
#print axioms actualUnitaryMatrix_inclusion_smooth
#print axioms actualUnitaryRowMultiply_val
#print axioms actualAmbientLeftRowMultiply_smooth
#print axioms actualUnitaryRowMultiply_smooth
end CannasHarness.Smooth.HW20ActualUnitaryRows

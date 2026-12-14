import CannasHarness.HW20ActualRowAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Intrinsic differential of the actual HW20(1) row-level inclusion on its
genuine Gram atlas. No external identification of the tangent is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

noncomputable section
open Set Function Filter
open scoped Matrix Matrix.Norms.Elementwise Manifold ContDiff Topology

namespace CannasHarness.Smooth.HW20ActualRowIntrinsic

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowOverlap
open CannasHarness.Smooth.HW20ActualRowFixedModel
open CannasHarness.Smooth.HW20ActualRowAtlas

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "M" => ActualRowFixedModel ι κ
local notation "Z" => ActualRowZero ι κ
local notation "IR" => (𝓘(ℝ,R))
local notation "IM" => (𝓘(ℝ,M))
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

/-- The literal manifold derivative, with the accepted native Gram charts. -/
def actualRowInclusionDifferential (z : Z) : M →L[ℝ] R :=
  letI := actualRowLevelChartedSpace ι κ
  mfderiv IM IR (Subtype.val : Z → R) z

/-- The genuine extended-chart expression agrees near the actual center
with the physical Gram parameter of the accepted chart. -/
theorem actualRowInclusion_hasMFDerivAt (z : Z) :
    letI := actualRowLevelChartedSpace ι κ
    HasMFDerivAt IM IR (Subtype.val : Z → R) z
      ((actualRowGramDerivative z.val).ker.subtypeL.comp
        (actualRowFixedModelEquiv z.val z.property).symm.toContinuousLinearMap) := by
  letI := actualRowLevelChartedSpace ι κ
  let c := actualRowChooseChart z
  let C := actualRowFixedChart c
  let L := (actualRowFixedModelEquiv z.val z.property).symm
  have hz : z ∈ C.source := actualRowChooseChart_source z
  have hc0 : C z = 0 := by
    change actualRowFixedChart c z = 0
    rw [actualRowFixedChart_apply,
      show c.chart z.val = 0 from actualRowAmbientChart_center c]
    exact map_zero _
  have he0 : extChartAt IM z z = 0 := by
    rw [extChartAt_coe,modelWithCornersSelf_coe,id_comp]
    exact hc0
  have hz0 : (0 : M) ∈ C.target := hc0 ▸ C.map_source hz
  have hEq : writtenInExtChartAt IM IR z (Subtype.val : Z → R) =ᶠ[𝓝 (0 : M)]
      (rowSliceParameter c ∘ L) := by
    filter_upwards [C.open_target.mem_nhds hz0] with u hu
    simp only [writtenInExtChartAt,extChartAt_coe_symm,modelWithCornersSelf_coe_symm,
      Function.comp_apply,ext_chart_model_space_apply,id_eq]
    exact actualRowFixedChart_symm_value c u hu
  have d := (actualRowFixedParameter_jet c).congr_of_eventuallyEq hEq
  refine ⟨continuous_subtype_val.continuousAt,?_⟩
  rw [he0]
  exact d.hasFDerivWithinAt

theorem actualRowInclusionDifferential_eq (z : Z) :
    actualRowInclusionDifferential z =
      ((actualRowGramDerivative z.val).ker.subtypeL.comp
        (actualRowFixedModelEquiv z.val z.property).symm.toContinuousLinearMap) := by
  letI := actualRowLevelChartedSpace ι κ
  exact (actualRowInclusion_hasMFDerivAt z).mfderiv

theorem actualRowInclusionDifferential_injective (z : Z) :
    Injective (actualRowInclusionDifferential z) := by
  rw [actualRowInclusionDifferential_eq]
  intro u v huv
  exact (actualRowFixedModelEquiv z.val z.property).symm.injective (Subtype.ext huv)

/-- Surjectivity onto the whole actual Gram kernel, not just an inclusion
in it or an equality of dimensions. The lift is the real chart equivalence. -/
theorem actualRowInclusionDifferential_range (z : Z) :
    (actualRowInclusionDifferential z).range = (actualRowGramDerivative z.val).ker := by
  ext X
  change (∃ u : M, actualRowInclusionDifferential z u = X) ↔ actualRowGramDerivative z.val X = 0
  rw [actualRowInclusionDifferential_eq]
  let E := actualRowFixedModelEquiv z.val z.property
  constructor
  · rintro ⟨u,rfl⟩
    exact (E.symm u).property
  · intro hx
    let v : ActualRowGramKernel z.val := ⟨X,hx⟩
    refine ⟨E v,?_⟩
    change ((E.symm (E v) : ActualRowGramKernel z.val) : R) = X
    rw [E.symm_apply_apply]

/-- Exact tangent image criterion in the printed rectangular matrices. -/
theorem actualRowInclusionDifferential_range_iff (z : Z) (X : R) :
    X ∈ (actualRowInclusionDifferential z).range ↔ z.val * Xᴴ + X * z.valᴴ = 0 := by
  rw [actualRowInclusionDifferential_range]
  change actualRowGramDerivative z.val X = 0 ↔ z.val * Xᴴ + X * z.valᴴ = 0
  constructor
  · intro h
    rw [← actualRowGramDerivative_coe z.val X,h]
    rfl
  · intro h
    apply Subtype.ext
    rw [actualRowGramDerivative_coe z.val X,h]
    rfl

#print axioms actualRowInclusion_hasMFDerivAt
#print axioms actualRowInclusionDifferential_eq
#print axioms actualRowInclusionDifferential_injective
#print axioms actualRowInclusionDifferential_range
#print axioms actualRowInclusionDifferential_range_iff
end CannasHarness.Smooth.HW20ActualRowIntrinsic

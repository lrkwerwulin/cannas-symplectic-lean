import CannasHarness.HW20ActualRowOverlap
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Actual fixed real model of the printed HW20(1) row level, derived from
the dimensions of the literal matrix space and Hermitian normal space. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

noncomputable section
open Set Function
open scoped Matrix Matrix.Norms.Elementwise ContDiff

namespace CannasHarness.Smooth.HW20ActualRowFixedModel

open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice
open CannasHarness.Smooth.HW20ActualRowOverlap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A : Matrix ι κ ℂ} {hA : A * Aᴴ = (1 : Matrix ι ι ℂ)}
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

private theorem matrixRealFinite (α β : Type*) [Fintype α] [Fintype β] :
    FiniteDimensional ℝ (Matrix α β ℂ) := by
  change FiniteDimensional ℝ (α → β → ℂ)
  infer_instance

attribute [local instance] matrixRealFinite

local instance : FiniteDimensional ℝ H :=
  inferInstanceAs (FiniteDimensional ℝ ↥(selfAdjoint.submodule ℝ S))

/-- Number of real coordinates is at this point expressed as the difference
of the two actual finite dimensions, not as an assumed cardinal. -/
def actualRowModelDim (ι κ : Type*) [Fintype ι] [Fintype κ] : ℕ :=
  Module.finrank ℝ (Matrix ι κ ℂ) - Module.finrank ℝ (selfAdjoint (Matrix ι ι ℂ))

abbrev ActualRowFixedModel (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  Fin (actualRowModelDim ι κ) → ℝ

/-- The true ambient continuous-linear splitting computes kernel rank for every center. -/
theorem actualRowKernel_finrank_add (A : R) (hA : A * Aᴴ = (1 : S)) :
    Module.finrank ℝ (ActualRowGramKernel A) + Module.finrank ℝ H =
      Module.finrank ℝ R := by
  have h := (actualRowAmbientSplit A hA).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at h
  exact h.symm

theorem actualRowKernel_finrank (A : R) (hA : A * Aᴴ = (1 : S)) :
    Module.finrank ℝ (ActualRowGramKernel A) = actualRowModelDim ι κ := by
  have h := actualRowKernel_finrank_add A hA
  change Module.finrank ℝ (ActualRowGramKernel A) = Module.finrank ℝ R - Module.finrank ℝ H
  rw [← h,Nat.add_sub_cancel]

/-- A continuous linear model change available *because* the actual ranks
agree, not a supplied identification of different local models. -/
def actualRowFixedModelEquiv (A : R) (hA : A * Aᴴ = (1 : S)) :
    ActualRowGramKernel A ≃L[ℝ] ActualRowFixedModel ι κ :=
  ContinuousLinearEquiv.ofFinrankEq ((actualRowKernel_finrank A hA).trans
    (Module.finrank_fin_fun ℝ).symm)

private theorem rowChartForward_mem (c : ActualRowAmbientChart A hA) (z : ActualRowZero ι κ)
    (hz : z ∈ rowSliceSource c) : (c.chart z.val).1 ∈ rowSliceTarget c := by
  change ((c.chart z.val).1,0) ∈ c.chart.target
  rw [← (actualRowAmbientChart_normal_zero_iff c z.val).mpr z.property]
  exact c.chart.map_source hz

private def rowChartInverse (c : ActualRowAmbientChart A hA) (u : ActualRowGramKernel A) :
    ActualRowZero ι κ := by
  classical
  exact if hu : u ∈ rowSliceTarget c then ⟨rowSliceParameter c u,rowSliceParameter_level c hu⟩
    else ⟨A,hA⟩

private theorem rowChartInverse_value (c : ActualRowAmbientChart A hA) (u : ActualRowGramKernel A)
    (hu : u ∈ rowSliceTarget c) : (rowChartInverse c u).val = rowSliceParameter c u := by
  simp only [rowChartInverse,dif_pos hu]

/-- Open partial homeomorphism extending the already verified local zero
slice, on exactly the original level source and the original kernel target. -/
def actualRowRawChart (c : ActualRowAmbientChart A hA) :
    OpenPartialHomeomorph (ActualRowZero ι κ) (ActualRowGramKernel A) where
  toPartialEquiv := {
    toFun := fun z ↦ (c.chart z.val).1
    invFun := rowChartInverse c
    source := rowSliceSource c
    target := rowSliceTarget c
    map_source' := fun _ hz ↦ rowChartForward_mem c _ hz
    map_target' := by
      intro u hu
      change (rowChartInverse c u).val ∈ c.chart.source
      rw [rowChartInverse_value c u hu]
      exact c.chart.map_target hu
    left_inv' := by
      intro z hz
      apply Subtype.ext
      change (rowChartInverse c (c.chart z.val).1).val = z.val
      rw [rowChartInverse_value c _ (rowChartForward_mem c z hz)]
      change c.chart.symm ((c.chart z.val).1,0) = z.val
      rw [← (actualRowAmbientChart_normal_zero_iff c z.val).mpr z.property]
      exact c.chart.left_inv hz
    right_inv' := by
      intro u hu
      change (c.chart (rowChartInverse c u).val).1 = u
      rw [rowChartInverse_value c u hu]
      exact congrArg Prod.fst (c.chart.right_inv hu) }
  open_source := rowSliceSource_open c
  open_target := rowSliceTarget_open c
  continuousOn_toFun :=
    (c.chart.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h ↦ h)).fst
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact (actualRowZeroSlice_ambient_smooth c).continuousOn.congr (rowChartInverse_value c)

theorem actualRowRawChart_symm_value (c : ActualRowAmbientChart A hA) (u : ActualRowGramKernel A)
    (hu : u ∈ rowSliceTarget c) :
    ((actualRowRawChart c).symm u).val = rowSliceParameter c u :=
  rowChartInverse_value c u hu

/-- Fixed model charts preserving exactly the same true literal row set. -/
def actualRowFixedChart (c : ActualRowAmbientChart A hA) :
    OpenPartialHomeomorph (ActualRowZero ι κ) (ActualRowFixedModel ι κ) :=
  (actualRowRawChart c).trans
    (actualRowFixedModelEquiv A hA).toHomeomorph.toOpenPartialHomeomorph

theorem actualRowFixedChart_source (c : ActualRowAmbientChart A hA) :
    (actualRowFixedChart c).source = rowSliceSource c := by
  rw [actualRowFixedChart,OpenPartialHomeomorph.trans_source]
  change rowSliceSource c ∩ (actualRowRawChart c) ⁻¹' univ = _
  rw [preimage_univ,inter_univ]

theorem actualRowFixedChart_target (c : ActualRowAmbientChart A hA) :
    (actualRowFixedChart c).target = (actualRowFixedModelEquiv A hA).symm ⁻¹' rowSliceTarget c := by
  rw [actualRowFixedChart,OpenPartialHomeomorph.trans_target]
  change univ ∩ (actualRowFixedModelEquiv A hA).symm ⁻¹' rowSliceTarget c = _
  rw [univ_inter]

theorem actualRowFixedChart_apply (c : ActualRowAmbientChart A hA) (z : ActualRowZero ι κ) :
    actualRowFixedChart c z = actualRowFixedModelEquiv A hA ((c.chart z.val).1) :=
  rfl

theorem actualRowFixedChart_symm_value (c : ActualRowAmbientChart A hA)
    (u : ActualRowFixedModel ι κ) (hu : u ∈ (actualRowFixedChart c).target) :
    ((actualRowFixedChart c).symm u).val =
      rowSliceParameter c ((actualRowFixedModelEquiv A hA).symm u) := by
  have h : (actualRowFixedModelEquiv A hA).symm u ∈ rowSliceTarget c := by
    rwa [actualRowFixedChart_target] at hu
  exact actualRowRawChart_symm_value c _ h

#print axioms actualRowKernel_finrank_add
#print axioms actualRowKernel_finrank
#print axioms actualRowFixedModelEquiv
#print axioms actualRowRawChart
#print axioms actualRowFixedChart_source
#print axioms actualRowFixedChart_target
#print axioms actualRowFixedChart_apply
#print axioms actualRowFixedChart_symm_value
end CannasHarness.Smooth.HW20ActualRowFixedModel

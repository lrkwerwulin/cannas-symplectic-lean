import CannasHarness.HW20ActualRowSlice

/-! Literal original row level, local zero slice, finite-dimensional real
smooth parameterization and exact differential into the ambient matrices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open CannasHarness.Smooth.HW20ActualRowGram
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowSlice

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
local notation "R" => Matrix ι κ ℂ
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

theorem actualHW20RowLocalZeroChart_RAW (A : R) (hA : A * Aᴴ = (1 : S)) :
    ∃ c : ActualRowAmbientChart A hA,
      IsOpen (rowSliceSource c) ∧ IsOpen (rowSliceTarget c) ∧
      (∀ B : R, (c.chart B).2 = 0 ↔ B * Bᴴ = (1 : S)) ∧
      Nonempty (↥(rowSliceSource c) ≃ₜ ↥(rowSliceTarget c)) ∧
      HasFDerivAt (fun u : ActualRowGramKernel A ↦ c.chart.symm (u,(0 : H)))
        ((actualRowGramDerivative A).ker.subtypeL) 0 := by
  obtain ⟨c⟩ := actualRowAmbientChart_nonempty A hA
  exact ⟨c,rowSliceSource_open c,rowSliceTarget_open c,
    actualRowAmbientChart_normal_zero_iff c,⟨actualRowZeroSlice c⟩,actualRowZeroSlice_ambient_jet c⟩

#print axioms actualHW20RowLocalZeroChart_RAW
end

import CannasHarness.Chapter22ActualSO3GramIdentityChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff
namespace CannasHarness.RAW.Chapter22ActualSO3GramIdentityChart
open CannasHarness.Chapter22ActualSO3GramIdentityChart

private def axisZ : Mat := Matrix.single 1 0 1-Matrix.single 0 1 1

private theorem axisZ_skew : axisZ ∈ skewModel := by
  rw [skewModel_mem_iff]
  simp only [axisZ,transpose_sub,transpose_single,neg_sub]

/-- A literal printed z-axis skew matrix occurs as the actual ambient
velocity of a curve in the real positively oriented group chart. -/
theorem raw_axis_z_actual_chart_velocity :
    let a : Skew := ⟨axisZ,axisZ_skew⟩
    HasDerivAt (fun s : ℝ ↦ (actualSO3IdentityGramChart.symm (s • a)).val) axisZ 0 := by
  let a : Skew := ⟨axisZ,axisZ_skew⟩
  change HasDerivAt (fun s : ℝ ↦ (actualSO3IdentityGramChart.symm (s • a)).val) axisZ 0
  have hs : HasDerivAt (fun s : ℝ ↦ s • a) a (0:ℝ) := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const a
  have h : HasFDerivAt (fun X : Skew ↦ (actualSO3IdentityGramChart.symm X).val)
      skewModel.subtypeL ((0:ℝ) • a) := by
    simpa only [zero_smul] using actualSO3IdentityGramChart_inverse_hasFDerivAt_zero
  exact h.comp_hasDerivAt (0:ℝ) hs

#print axioms raw_axis_z_actual_chart_velocity
end CannasHarness.RAW.Chapter22ActualSO3GramIdentityChart

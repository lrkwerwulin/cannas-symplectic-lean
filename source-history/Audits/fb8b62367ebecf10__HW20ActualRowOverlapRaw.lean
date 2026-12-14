import CannasHarness.HW20ActualRowOverlap

/-! The actual matrix is preserved under a smooth two-sided transition on
the literal original row-chart intersection, not a quotient-model surrogate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open CannasHarness.Smooth.HW20ActualRowLevel
open CannasHarness.Smooth.HW20ActualRowOverlap

section
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {A B : Matrix ι κ ℂ}
  {hA : A * Aᴴ = (1 : Matrix ι ι ℂ)} {hB : B * Bᴴ = (1 : Matrix ι ι ℂ)}
local notation "S" => Matrix ι ι ℂ
local notation "H" => (selfAdjoint S : Type _)

local instance : NormedAddCommGroup H :=
  (selfAdjoint.submodule ℝ S).normedAddCommGroup

local instance : NormedSpace ℝ H :=
  inferInstanceAs (NormedSpace ℝ ↥(selfAdjoint.submodule ℝ S))

theorem actualHW20RowTrueOverlap_RAW (c : ActualRowAmbientChart A hA)
    (d : ActualRowAmbientChart B hB) :
    IsOpen (actualRowOverlap c d) ∧ IsOpen (actualRowOverlap d c) ∧
    ContDiffOn ℝ ∞ (actualRowTransition c d) (actualRowOverlap c d) ∧
    ContDiffOn ℝ ∞ (actualRowTransition d c) (actualRowOverlap d c) ∧
    ∃ e : ↥(actualRowOverlap c d) ≃ₜ ↥(actualRowOverlap d c),
      ∀ u : ↥(actualRowOverlap c d),
        (e u).val = actualRowTransition c d u.val ∧
        d.chart.symm ((e u).val,(0 : H)) = c.chart.symm (u.val,(0 : H)) := by
  exact ⟨actualRowOverlap_open c d,actualRowOverlap_open d c,actualRowTransition_smooth c d,
    actualRowTransition_smooth d c,actualRowTransitionHomeomorph c d,
    fun u ↦ ⟨rfl,actualRowTransition_same_matrix c d u.property⟩⟩

#print axioms actualHW20RowTrueOverlap_RAW
end

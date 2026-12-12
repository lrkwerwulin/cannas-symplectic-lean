import CannasHarness.Chapter29FiniteFacetSupportPolar

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set
namespace RawActualFiniteFacetSupportPolar
open CannasHarness.Chapter29FiniteFacetSupportPolar

private def normal (b : Bool) : ℝ := if b then 1 else -1
private def bound (b : Bool) : ℝ := if b then 1 else 0
local notation "P" => finiteHalfspacePolytope normal bound Finset.univ

private theorem zero_feasible : (0 : ℝ→L[ℝ]ℝ)∈P := by
  intro i _
  cases i <;> norm_num [normal,bound]

private theorem id_feasible : ContinuousLinearMap.id ℝ ℝ∈P := by
  intro i _
  cases i <;> norm_num [normal,bound]

/-- At the true lower wall, the actual outward direction supports;
the proof uses the original finite inequality. -/
theorem raw_lower_normal_supports :
    ∀ y∈P,y (-1)≤(0:ℝ→L[ℝ]ℝ) (-1) :=
  fun _y hy↦hy false (Finset.mem_univ false)

/-- The same genuine interval rules out the opposite normal. -/
theorem raw_lower_opposite_not_support :
    ¬(∀y∈P,y 1≤(0:ℝ→L[ℝ]ℝ) 1) := by
  intro h
  have hn := h (ContinuousLinearMap.id ℝ ℝ) id_feasible
  norm_num at hn

theorem raw_lower_support_in_actual_normal_span :
    (-1:ℝ)∈Submodule.span ℝ {z:ℝ | ∃i∈(Finset.univ:Finset Bool),
      (0:ℝ→L[ℝ]ℝ) (normal i)=bound i∧normal i=z} :=
  nativeFinite_support_mem_active_span normal bound Finset.univ 0 zero_feasible (-1) raw_lower_normal_supports

/-- Positive motion enters the ACTUAL interval through its lower endpoint. -/
theorem raw_interval_has_true_inward_window :
    ∃r:ℝ,0<r∧∀t∈Ico 0 r,
      (0:ℝ→L[ℝ]ℝ)+t•ContinuousLinearMap.id ℝ ℝ∈P := by
  apply nativeFiniteFeasibleDirection normal bound Finset.univ _ _ zero_feasible
  intro i _ h
  cases i
  · change (-1:ℝ)≤0
    norm_num
  · change (0:ℝ)=1 at h
    exact (zero_ne_one h).elim

end RawActualFiniteFacetSupportPolar

#print axioms CannasHarness.Chapter29FiniteFacetSupportPolar.finiteHalfspacePolytope
#print axioms CannasHarness.Chapter29FiniteFacetSupportPolar.nativeFiniteFeasibleDirection
#print axioms CannasHarness.Chapter29FiniteFacetSupportPolar.nativeFinite_support_iff_directionPolar
#print axioms CannasHarness.Chapter29FiniteFacetSupportPolar.nativeFinite_support_mem_active_span
#print axioms CannasHarness.Chapter29FiniteFacetSupportPolar.nativeFinite_support_iff_active_basis
#print axioms RawActualFiniteFacetSupportPolar.raw_lower_normal_supports
#print axioms RawActualFiniteFacetSupportPolar.raw_lower_opposite_not_support
#print axioms RawActualFiniteFacetSupportPolar.raw_lower_support_in_actual_normal_span
#print axioms RawActualFiniteFacetSupportPolar.raw_interval_has_true_inward_window

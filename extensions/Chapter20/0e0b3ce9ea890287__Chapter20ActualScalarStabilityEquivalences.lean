import CannasHarness.Chapter20ActualScalarStrictConvexSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! The four original scalar stability conditions are equivalent.
The reverse argument explicitly produces an actual minimizer from
the two separate real tails, with no imported finite-dimensional
coercivity equivalence or supplied optimizer. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Topology
namespace CannasHarness.Smooth.HW15Scalar

theorem actual_scalar_global_min_of_two_tails {f : ℝ → ℝ}
    (hf : Continuous f) (hleft : Tendsto f atBot atTop) (hright : Tendsto f atTop atTop) :
    ∃ x : ℝ, IsMinOn f univ x := by
  obtain ⟨l,hl⟩ := eventually_atBot.1 ((tendsto_atTop.1 hleft) (f 0))
  obtain ⟨r,hr⟩ := eventually_atTop.1 ((tendsto_atTop.1 hright) (f 0))
  let a := min l 0
  let b := max r 0
  have hzero : (0 : ℝ) ∈ Icc a b := ⟨min_le_right _ _,le_max_right _ _⟩
  obtain ⟨m,_,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hzero⟩ hf.continuousOn
  have hm₀ : f m ≤ f 0 := hmin hzero
  refine ⟨m,?_⟩
  intro x _
  by_cases hx₁ : a ≤ x
  · by_cases hx₂ : x ≤ b
    · exact hmin ⟨hx₁,hx₂⟩
    · have hbx : b ≤ x := (lt_of_not_ge hx₂).le
      exact hm₀.trans (hr x ((le_max_left r 0).trans hbx))
  · have hxa : x ≤ a := (lt_of_not_ge hx₁).le
    exact hm₀.trans (hl x (hxa.trans (min_le_left l 0)))

theorem actual_scalar_local_min_deriv_zero {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) {a : ℝ} (ha : IsLocalMin f a) : deriv f a = 0 :=
  ha.hasDerivAt_eq_zero (hf a).hasDerivAt

theorem actual_scalar_critical_unique_global_min {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x)
    {a : ℝ} (ha : deriv f a = 0) : IsMinOn f univ a ∧
      ∀ x : ℝ, IsMinOn f univ x → x = a := by
  have hmin := actual_scalar_critical_strict_min hf hstrict ha
  refine ⟨?_,?_⟩
  · apply isMinOn_iff.mpr
    intro x _
    rcases eq_or_ne x a with he | hne
    · exact le_of_eq (congrArg f he.symm)
    · exact (hmin x hne).le
  · intro x hx
    by_contra hne
    exact ((hmin x hne).not_ge (hx (mem_univ a)))

/-- The original four alternatives, expressed by the native scalar
derivatives, actual minima and actual limits at both ends of ℝ. -/
theorem actual_scalar_stability_four_iff {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hstrict : ∀ x : ℝ, 0 < deriv (deriv f) x) :
    let A := ∃ x : ℝ, deriv f x = 0
    let B := ∃ x : ℝ, IsLocalMin f x
    let C := ∃! x : ℝ, IsMinOn f univ x
    let D := Tendsto f atBot atTop ∧ Tendsto f atTop atTop
    (A ↔ B) ∧ (A ↔ C) ∧ (A ↔ D) := by
  dsimp only
  have hAC : (∃ x : ℝ, deriv f x = 0) → (∃! x : ℝ, IsMinOn f univ x) := by
    rintro ⟨x,hx⟩
    obtain ⟨hm,huni⟩ := actual_scalar_critical_unique_global_min hf hstrict hx
    exact ⟨x,hm,huni⟩
  have hCB : (∃! x : ℝ, IsMinOn f univ x) → (∃ x : ℝ, IsLocalMin f x) := by
    rintro ⟨x,hm,_⟩
    exact ⟨x,hm.isLocalMin univ_mem⟩
  have hBA : (∃ x : ℝ, IsLocalMin f x) → (∃ x : ℝ, deriv f x = 0) :=
    fun ⟨x,hx⟩ => ⟨x,actual_scalar_local_min_deriv_zero hf hx⟩
  refine ⟨⟨fun h => hCB (hAC h),hBA⟩,⟨hAC,fun h => hBA (hCB h)⟩,?_⟩
  constructor
  · rintro ⟨x,hx⟩
    exact actual_scalar_two_tails_of_critical hf hstrict hx
  · rintro ⟨hl,hr⟩
    obtain ⟨x,hx⟩ := actual_scalar_global_min_of_two_tails hf.continuous hl hr
    exact ⟨x,actual_scalar_local_min_deriv_zero hf (hx.isLocalMin univ_mem)⟩

#print axioms actual_scalar_global_min_of_two_tails
#print axioms actual_scalar_local_min_deriv_zero
#print axioms actual_scalar_critical_unique_global_min
#print axioms actual_scalar_stability_four_iff

end CannasHarness.Smooth.HW15Scalar

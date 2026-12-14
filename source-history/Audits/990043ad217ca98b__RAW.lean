import CannasHarness.Chapter20ActualScalarStabilityEquivalences
import Mathlib.Analysis.Calculus.ContDiff.Deriv

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace CannasRawHW15Scalar
open CannasHarness.Smooth.HW15Scalar

theorem literal_scalar_stability (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hconv : ∀ t : ℝ, 0 < deriv (fun y => deriv f y) t) :
    ((∃ x : ℝ, deriv f x = 0) ↔ (∃ x : ℝ, ∀ᶠ y in 𝓝 x, f x ≤ f y)) ∧
    ((∃ x : ℝ, deriv f x = 0) ↔ (∃! x : ℝ, ∀ y : ℝ, f x ≤ f y)) ∧
    ((∃ x : ℝ, deriv f x = 0) ↔
      (Tendsto f atBot atTop ∧ Tendsto f atTop atTop)) := by
  have hd := (contDiff_infty.mp hf 1).differentiable_one
  simpa only [IsLocalMin,IsMinFilter,isMinOn_iff,mem_univ,true_implies] using
    actual_scalar_stability_four_iff hd hconv

theorem literal_scalar_unique_value_at_critical (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hconv : ∀ t : ℝ, 0 < deriv (fun y => deriv f y) t)
    (x : ℝ) (hx : deriv f x = 0) : ∀ y : ℝ, y ≠ x → f x < f y :=
  actual_scalar_critical_strict_min (contDiff_infty.mp hf 1).differentiable_one hconv hx

#print axioms literal_scalar_stability
#print axioms literal_scalar_unique_value_at_critical

end CannasRawHW15Scalar

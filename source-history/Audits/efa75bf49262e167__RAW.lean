import CannasHarness.Chapter20ActualHW15NonstableExponentialGraph

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_1

theorem literalNonstableExponentialGraphs (a : ℝ) (ha : 0 ≤ a) :
    StrictMono (fun x : ℝ => Real.exp x + a*x) ∧
    (∀ x : ℝ, a*x < Real.exp x + a*x) ∧
    Tendsto (fun x : ℝ => Real.exp x + a*x) atTop atTop ∧
    Tendsto (fun x : ℝ => Real.exp x + a*x-a*x) atBot (𝓝 0) ∧
    (a = 0 → Set.range (fun x : ℝ => Real.exp x + a*x) = Ioi 0 ∧
      Tendsto (fun x : ℝ => Real.exp x + a*x) atBot (𝓝 0)) ∧
    (0 < a → Set.range (fun x : ℝ => Real.exp x + a*x) = univ ∧
      Tendsto (fun x : ℝ => Real.exp x + a*x) atBot atBot) :=
  homework15_nonstable_exp_graph ha

#print axioms literalNonstableExponentialGraphs
end CannasHarness.Audit.HW15_1

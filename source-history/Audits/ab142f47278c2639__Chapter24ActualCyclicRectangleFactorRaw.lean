import CannasHarness.Chapter24ActualCyclicRectangleFactor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Chapter24ActualCyclicRectangleFactorRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicRectangleFactor

theorem original_cyclic_rectangle_descends_at_all_levels_raw {n : ℕ}
    (O : Set (Reduced n × ℝ)) (hO : IsOpen O) (l u a : ℝ) (ha : l < a ∧ a < u)
    (H : Full n → ℝ)
    (hH : ContDiffOn ℝ ∞ H
      {z | ((z.1.1,z.2.1),z.2.2) ∈ O ∧ l < z.1.2 ∧ z.1.2 < u})
    (hzero : ∀ z ∈ {z : Full n | ((z.1.1,z.2.1),z.2.2) ∈ O ∧
      l < z.1.2 ∧ z.1.2 < u}, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0) :
    let π : Full n → Reduced n × ℝ := fun z => ((z.1.1,z.2.1),z.2.2)
    let U := {z : Full n | π z ∈ O ∧ l < z.1.2 ∧ z.1.2 < u}
    IsOpen U ∧ π '' U = O ∧ ∃ K : Reduced n × ℝ → ℝ,
      ContDiffOn ℝ ∞ K O ∧ EqOn H (K ∘ π) U ∧
      (∀ p ∈ O, K p = H ((p.1.1,a),(p.1.2,p.2))) ∧
      ∀ L : Reduced n × ℝ → ℝ, EqOn H (L ∘ π) U → EqOn L K O := by
  exact ⟨cyclicProductRectangle_open hO l u,rectangleFamilyCoordinates_image ha,
    anchorHamiltonian H a,anchorHamiltonian_smooth_on_family ha H hH,
    anchorHamiltonian_factors_on_rectangle hO ha H hH hzero,
    (fun _ _ => rfl),fun L hL => anchorHamiltonian_unique_on_family ha H L hL⟩

#print axioms original_cyclic_rectangle_descends_at_all_levels_raw
end CannasHarness.Chapter24ActualCyclicRectangleFactorRaw

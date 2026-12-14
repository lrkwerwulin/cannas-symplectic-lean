import CannasHarness.Chapter24ActualDarbouxReductionRows

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators

namespace CannasHarness.Chapter24ActualDarbouxReductionRowsRaw
open Chapter24ActualDarbouxReductionRows

theorem original_adapted_Darboux_Hamilton_rows_raw {n : ℕ}
    (H : Full n → ℝ) (a c : ℝ) (r : Reduced n) (L : Full n →L[ℝ] ℝ)
    (X : Full n) (hH : HasFDerivAt H L ((r.1,a),(r.2,c)))
    (hX : ∀ v : Full n,
      (∑ i, (X.1.1 i * v.2.1 i - v.1.1 i * X.2.1 i)) +
        X.1.2 * v.2.2 - v.1.2 * X.2.2 = L v)
    (hcyc : L (((0 : N n),1),((0 : N n),0)) = 0) :
    (∀ v : Reduced n,
      (∑ i, (X.1.1 i * v.2 i - v.1 i * X.2.1 i)) =
        fderiv ℝ (fun p : Reduced n => H ((p.1,a),(p.2,c))) r v) ∧
      (∀ i : Fin n,
        X.1.1 i = fderiv ℝ (fun p : Reduced n => H ((p.1,a),(p.2,c))) r (0,Pi.single i 1) ∧
        X.2.1 i = -fderiv ℝ (fun p : Reduced n => H ((p.1,a),(p.2,c))) r (Pi.single i 1,0)) ∧
      X.1.2 = L (((0 : N n),0),((0 : N n),1)) ∧ X.2.2 = 0 :=
  ⟨actual_reducedDarboux_tangent H a c r L X hH hX,
    actual_reducedDarboux_component_rows H a c r L X hH hX,
    (actual_last_Darboux_tangent_rows L X hX).1,
    actual_cyclic_last_momentum_zero L X hX hcyc⟩

#print axioms original_adapted_Darboux_Hamilton_rows_raw
end CannasHarness.Chapter24ActualDarbouxReductionRowsRaw

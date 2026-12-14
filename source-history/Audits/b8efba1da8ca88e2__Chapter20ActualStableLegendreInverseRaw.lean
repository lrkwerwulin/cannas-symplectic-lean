import CannasHarness.Chapter20ActualStableLegendreInverse

/- Literal stable-open diffeomorphism and true inverse Hessian. -/
set_option autoImplicit false
set_option warningAsError true

open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualStableLegendreInverse

open CannasHarness.Chapter20ActualStableLegendreInverse

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

theorem raw_original_prop20_7_diffeomorphism_onto_literal_stable_image
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    ∃ e : OpenPartialHomeomorph V D,
      e.source = univ ∧
      e.target = {l : D | ∀ B : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → B ≤ F x - l x} ∧
      (e : V → D) = fderiv ℝ F ∧
      ContDiff ℝ ∞ (e : V → D) ∧ ContDiffOn ℝ ∞ (e.symm : D → V) e.target :=
  ⟨actualStableLegendre F hF hp,original_prop20_7_stable_diffeomorphism F hF hp⟩

theorem raw_stable_covector_actual_inverse_hessian_of_the_same_diffeomorphism
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : ∀ B : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → B ≤ F x - l x) :
    let e := actualStableLegendre F hF hp
    ∃ A : V ≃L[ℝ] D,
      (A : V →L[ℝ] D) = fderiv ℝ (fderiv ℝ F) (e.symm l) ∧
      HasFDerivAt (e.symm : D → V) (A.symm : D →L[ℝ] V) l :=
  stableInverse_actual_derivative F hF hp l hl

#print axioms raw_original_prop20_7_diffeomorphism_onto_literal_stable_image
#print axioms raw_stable_covector_actual_inverse_hessian_of_the_same_diffeomorphism

end CannasHarness.RAW.Chapter20ActualStableLegendreInverse

namespace CannasHarness.RAW.Chapter20ActualStableConvexDual

open CannasHarness.Chapter20ActualStableLegendreInverse
open CannasHarness.Chapter20ActualStableConvexDual

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "D" => (V →L[ℝ] ℝ)

theorem raw_actual_book_dual_value_and_momentum_derivative_on_literal_stable_image
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : D) (hl : ∀ B : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → B ≤ F x - l x) :
    let p := (actualStableLegendre F hF hp).symm l
    (sSup (Set.range fun x : V => l x - F x) = l p - F p) ∧
      ∀ k : D, fderiv ℝ (fun a : D => sSup (Set.range fun x : V => a x - F x)) l k = k p :=
  ⟨actualConvexDual_attained_value F hF hp l hl,
    original_theorem20_9_evaluation F hF hp l hl⟩

#print axioms raw_actual_book_dual_value_and_momentum_derivative_on_literal_stable_image

end CannasHarness.RAW.Chapter20ActualStableConvexDual

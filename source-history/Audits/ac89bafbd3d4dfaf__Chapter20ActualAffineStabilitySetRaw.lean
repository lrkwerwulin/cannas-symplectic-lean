import CannasHarness.Chapter20ActualAffineStabilitySet

/- Literal book Hessian and affine perturbation with no growth assumed. -/
set_option autoImplicit false
set_option warningAsError true

open Set Filter Bornology Topology
open scoped ContDiff

namespace CannasHarness.RAW.Chapter20ActualAffineStabilitySet

open CannasHarness.Chapter20ActualAffineStabilitySet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem raw_original_prop20_5_coercive_affine_tilts_open_and_convex
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) :
    let S : Set (V →L[ℝ] ℝ) :=
      {l | ∀ B : ℝ, ∃ R : ℝ, ∀ x : V, R ≤ ‖x‖ → B ≤ F x - l x}
    IsOpen S ∧ Convex ℝ S :=
  original_prop20_5 F hF hp

theorem raw_coercive_tilt_has_uniform_positive_linear_margin
    (F : V → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v)
    (l : V →L[ℝ] ℝ) (hl : Tendsto (fun x : V => F x - l x) (cobounded V) atTop) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ x : V, R ≤ ‖x‖ → F 0 + c * ‖x‖ ≤ F x - l x :=
  stableTilt_linear_margin F (convexOn_of_book_hessian F hF hp) l
    ((mem_stableSet_iff_tendsto F l).mpr hl)

#print axioms raw_original_prop20_5_coercive_affine_tilts_open_and_convex
#print axioms raw_coercive_tilt_has_uniform_positive_linear_margin

end CannasHarness.RAW.Chapter20ActualAffineStabilitySet

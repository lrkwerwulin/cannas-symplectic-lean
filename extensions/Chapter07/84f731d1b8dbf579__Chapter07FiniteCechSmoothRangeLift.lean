import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set
open scoped ContDiff

namespace CannasHarness.Chapter07FiniteCechSmoothRangeLift

variable {V W X : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One fixed linear section of the image, not a pointwise choice of primitives. -/
def imageSection (D : V →L[ℝ] W) : D.range →L[ℝ] V :=
  (D.rangeRestrict.exists_rightInverse_of_surjective (by simp)).choose

omit [FiniteDimensional ℝ W] in
theorem imageSection_right (D : V →L[ℝ] W) (w : D.range) :
    D.rangeRestrict (imageSection D w) = w :=
  congrArg (fun L : D.range →L[ℝ] D.range => L w)
    (D.rangeRestrict.exists_rightInverse_of_surjective (by simp)).choose_spec

/-- A fixed projection onto the image. Finite dimension makes its algebraic splitting continuous. -/
def imageProjection (D : V →L[ℝ] W) : W →L[ℝ] D.range :=
  D.range.subtype.leftInverse.toContinuousLinearMap

omit [FiniteDimensional ℝ V] in
theorem imageProjection_subtype (D : V →L[ℝ] W) (w : D.range) :
    imageProjection D w.val = w :=
  LinearMap.leftInverse_apply_of_inj D.range.ker_subtype w

/-- An actual global continuous linear solution operator for all compatible right sides. -/
def solve (D : V →L[ℝ] W) : W →L[ℝ] V :=
  (imageSection D).comp (imageProjection D)

theorem solve_eq (D : V →L[ℝ] W) {w : W} (hw : w ∈ D.range) :
    D (solve D w) = w := by
  have h := imageSection_right D (⟨w, hw⟩ : D.range)
  have hp := imageProjection_subtype D (⟨w, hw⟩ : D.range)
  change D (imageSection D (imageProjection D w)) = w
  rw [hp]
  exact congrArg Subtype.val h

theorem solve_norm_le (D : V →L[ℝ] W) (w : W) :
    ‖solve D w‖ ≤ ‖solve D‖ * ‖w‖ :=
  (solve D).le_opNorm w

/-- Compatible smooth finite cochain data have a constructed jointly smooth lift.
Only pointwise image-membership is assumed; the primitive family is not an input. -/
theorem smooth_family_lift {s : Set X} {b : X → W}
    (D : V →L[ℝ] W) (hb : ContDiffOn ℝ ∞ b s)
    (hex : ∀ x ∈ s, ∃ v : V, D v = b x) :
    ContDiffOn ℝ ∞ (fun x => solve D (b x)) s ∧
      ∀ x ∈ s, D (solve D (b x)) = b x := by
  constructor
  · exact (solve D).contDiff.comp_contDiffOn hb
  · intro x hx
    exact solve_eq D (hex x hx)

/-- The same fixed operator commutes with differentiation in every parameter direction. -/
theorem hasFDerivAt_solution {b : X → W} {b' : X →L[ℝ] W} {x : X}
    (D : V →L[ℝ] W) (hb : HasFDerivAt b b' x) :
    HasFDerivAt (fun y => solve D (b y)) ((solve D).comp b') x :=
  (solve D).hasFDerivAt.comp x hb

/-- Image compatibility alone gives a genuine projector; no metric or pseudoinverse is supplied. -/
theorem solve_normalization (D : V →L[ℝ] W) (w : W) :
    solve D (D (solve D w)) = solve D w := by
  change imageSection D (imageProjection D (D (imageSection D (imageProjection D w)))) = _
  have h := imageSection_right D (imageProjection D w)
  have hp := imageProjection_subtype D (D.rangeRestrict (imageSection D (imageProjection D w)))
  change imageSection D (imageProjection D ((D.rangeRestrict (imageSection D (imageProjection D w))).val)) = _
  rw [hp, h]
  rfl

#print axioms imageSection_right
#print axioms solve_eq
#print axioms smooth_family_lift
#print axioms hasFDerivAt_solution
#print axioms solve_normalization
end CannasHarness.Chapter07FiniteCechSmoothRangeLift

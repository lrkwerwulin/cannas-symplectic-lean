import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The seven-dimensional cross product for the printed S⁶ example

Use the genuine 7-dimensional Euclidean model. The oriented three-form in zero-based
coordinates is 012+034+056+135−146−236−245. The polynomial identities, actual
continuous bilinear operator, and smooth dependence are proved directly, without
assuming an octonion algebra or an abstract cross-product identity.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

noncomputable section
open scoped ContDiff RealInnerProductSpace BigOperators
namespace CannasHarness.Chapter13ActualSixSphere

abbrev E7 := EuclideanSpace ℝ (Fin 7)

def actualDetTwo (x y : E7) (i j : Fin 7) : ℝ :=
  x i * y j - x j * y i

def actualCrossSeven (x y : E7) : E7 := WithLp.toLp 2 ![
  actualDetTwo x y 1 2 + actualDetTwo x y 3 4 + actualDetTwo x y 5 6,
  actualDetTwo x y 2 0 + actualDetTwo x y 3 5 - actualDetTwo x y 4 6,
  actualDetTwo x y 0 1 - actualDetTwo x y 3 6 - actualDetTwo x y 4 5,
  actualDetTwo x y 4 0 + actualDetTwo x y 5 1 - actualDetTwo x y 6 2,
  actualDetTwo x y 0 3 - actualDetTwo x y 6 1 - actualDetTwo x y 5 2,
  actualDetTwo x y 6 0 + actualDetTwo x y 1 3 - actualDetTwo x y 2 4,
  actualDetTwo x y 0 5 - actualDetTwo x y 1 4 - actualDetTwo x y 2 3]

theorem crossSeven_apply0 (x y : E7) : actualCrossSeven x y 0 =
    actualDetTwo x y 1 2 + actualDetTwo x y 3 4 + actualDetTwo x y 5 6 := rfl
theorem crossSeven_apply1 (x y : E7) : actualCrossSeven x y 1 =
    actualDetTwo x y 2 0 + actualDetTwo x y 3 5 - actualDetTwo x y 4 6 := rfl
theorem crossSeven_apply2 (x y : E7) : actualCrossSeven x y 2 =
    actualDetTwo x y 0 1 - actualDetTwo x y 3 6 - actualDetTwo x y 4 5 := rfl
theorem crossSeven_apply3 (x y : E7) : actualCrossSeven x y 3 =
    actualDetTwo x y 4 0 + actualDetTwo x y 5 1 - actualDetTwo x y 6 2 := rfl
theorem crossSeven_apply4 (x y : E7) : actualCrossSeven x y 4 =
    actualDetTwo x y 0 3 - actualDetTwo x y 6 1 - actualDetTwo x y 5 2 := rfl
theorem crossSeven_apply5 (x y : E7) : actualCrossSeven x y 5 =
    actualDetTwo x y 6 0 + actualDetTwo x y 1 3 - actualDetTwo x y 2 4 := rfl
theorem crossSeven_apply6 (x y : E7) : actualCrossSeven x y 6 =
    actualDetTwo x y 0 5 - actualDetTwo x y 1 4 - actualDetTwo x y 2 3 := rfl

attribute [local simp] crossSeven_apply0 crossSeven_apply1 crossSeven_apply2 crossSeven_apply3
  crossSeven_apply4 crossSeven_apply5 crossSeven_apply6 actualDetTwo

private theorem actual_e7_ext (x y : E7)
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (h4 : x 4 = y 4) (h5 : x 5 = y 5) (h6 : x 6 = y 6) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

def actualDotSeven (x y : E7) : ℝ :=
  x 0 * y 0 + (x 1 * y 1 + (x 2 * y 2 + (x 3 * y 3 +
    (x 4 * y 4 + (x 5 * y 5 + x 6 * y 6)))))

theorem actual_dot_seven_eq_inner (x y : E7) :
    actualDotSeven x y = ⟪x,y⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  unfold actualDotSeven
  rfl

theorem actual_cross_seven_left_orthogonal (x y : E7) :
    ⟪x,actualCrossSeven x y⟫ = 0 := by
  rw [← actual_dot_seven_eq_inner]
  simp only [actualDotSeven, crossSeven_apply0, crossSeven_apply1, crossSeven_apply2,
    crossSeven_apply3, crossSeven_apply4, crossSeven_apply5, crossSeven_apply6, actualDetTwo]
  ring

theorem actual_cross_seven_skew (x y z : E7) :
    ⟪actualCrossSeven x y,z⟫ = -⟪y,actualCrossSeven x z⟫ := by
  rw [← actual_dot_seven_eq_inner, ← actual_dot_seven_eq_inner]
  simp only [actualDotSeven, crossSeven_apply0, crossSeven_apply1, crossSeven_apply2,
    crossSeven_apply3, crossSeven_apply4, crossSeven_apply5, crossSeven_apply6, actualDetTwo]
  ring

/-- The genuine octonionic cross-product identity, proved by signed coordinates. -/
theorem actual_cross_seven_double (x y : E7) :
    actualCrossSeven x (actualCrossSeven x y) =
      ⟪x,y⟫ • x - ⟪x,x⟫ • y := by
  rw [← actual_dot_seven_eq_inner, ← actual_dot_seven_eq_inner]
  apply actual_e7_ext <;> simp [actualDotSeven, smul_eq_mul] <;> ring

theorem actual_cross_seven_antisymmetric (x y : E7) :
    actualCrossSeven x y = -(actualCrossSeven y x) := by
  apply actual_e7_ext <;> simp <;> ring

/-- Actual left multiplication by x as a continuous real operator. -/
def actualCrossSevenLeft (x : E7) : E7 →L[ℝ] E7 :=
  (show E7 →ₗ[ℝ] E7 from {
    toFun := actualCrossSeven x
    map_add' := by
      intro y z
      apply actual_e7_ext <;> simp <;> ring
    map_smul' := by
      intro r y
      apply actual_e7_ext <;> simp [smul_eq_mul] <;> ring
  }).toContinuousLinearMap

theorem actual_cross_seven_left_apply (x y : E7) :
    actualCrossSevenLeft x y = actualCrossSeven x y := rfl

/-- Genuine jointly continuous bilinearity on the Euclidean space. -/
def actualCrossSevenBilinear : E7 →L[ℝ] E7 →L[ℝ] E7 :=
  (show E7 →ₗ[ℝ] (E7 →L[ℝ] E7) from {
    toFun := actualCrossSevenLeft
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro z
      change actualCrossSeven (x+y) z = actualCrossSeven x z + actualCrossSeven y z
      apply actual_e7_ext <;> simp <;> ring
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro z
      change actualCrossSeven (r • x) z = r • actualCrossSeven x z
      apply actual_e7_ext <;> simp [smul_eq_mul] <;> ring
  }).toContinuousLinearMap

theorem actual_cross_seven_bilinear_apply (x y : E7) :
    actualCrossSevenBilinear x y = actualCrossSeven x y := rfl

theorem actual_cross_seven_operator_smooth :
    ContDiff ℝ ∞ actualCrossSevenLeft := actualCrossSevenBilinear.contDiff

theorem actual_cross_seven_pair_smooth :
    ContDiff ℝ ∞ (fun q : E7 × E7 => actualCrossSeven q.1 q.2) :=
  ((actual_cross_seven_operator_smooth).comp contDiff_fst).clm_apply contDiff_snd

#print axioms actualCrossSeven
#print axioms actual_dot_seven_eq_inner
#print axioms actual_cross_seven_left_orthogonal
#print axioms actual_cross_seven_skew
#print axioms actual_cross_seven_double
#print axioms actual_cross_seven_antisymmetric
#print axioms actualCrossSevenLeft
#print axioms actual_cross_seven_left_apply
#print axioms actualCrossSevenBilinear
#print axioms actual_cross_seven_bilinear_apply
#print axioms actual_cross_seven_operator_smooth
#print axioms actual_cross_seven_pair_smooth
end CannasHarness.Chapter13ActualSixSphere

import CannasHarness.Chapter14ActualComplexAtlasUnderlyingReal
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Actual forward and inverse chart differentials and the true overlap derivative

The underlying real differentiable structure below is derived from the
given complex atlas, not supplied as a second atlas. The actual open
overlap is complex differentiable there. The real chain rule and scalar
restriction identify its derivative with the two named chart maps.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section ModelJ
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E]

def cxAtlasModelJ : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ Complex.I

theorem cx_atlas_model_J_value (z : E) : cxAtlasModelJ E z = Complex.I • z :=
  rfl

theorem cx_atlas_model_J_square (z : E) : cxAtlasModelJ E (cxAtlasModelJ E z) = -z := by
  change Complex.I • (Complex.I • z) = -z
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

end ModelJ

section Atlas
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

variable [IsManifold 𝓘(ℂ,E) 1 M]
local instance : IsManifold 𝓘(ℝ,E) 1 M := cx_same_complex_atlas_real E M 1

abbrev cxRealChartD (a x : M) : TangentSpace IR x →L[ℝ] E :=
  mfderiv IR IR (extChartAt IR a) x

abbrev cxRealChartDInv (a x : M) : E →L[ℝ] TangentSpace IR x :=
  mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)

theorem cx_real_chart_deriv_left (a x : M) (h : x ∈ (chartAt E a).source) :
    (cxRealChartDInv E M a x).comp (cxRealChartD E M a x) =
      ContinuousLinearMap.id ℝ (TangentSpace IR x) :=
  mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := IR)
    (by rwa [extChartAt_source])

theorem cx_real_chart_deriv_right (a x : M) (h : x ∈ (chartAt E a).source) :
    (cxRealChartD E M a x).comp (cxRealChartDInv E M a x) = ContinuousLinearMap.id ℝ E :=
  mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := IR)
    (by rwa [extChartAt_source])

def cxNativeRealChartDerivEquiv (a x : M) (h : x ∈ (chartAt E a).source) :
    TangentSpace IR x ≃L[ℝ] E where
  toFun := cxRealChartD E M a x
  invFun := cxRealChartDInv E M a x
  left_inv := fun v => DFunLike.congr_fun (cx_real_chart_deriv_left E M a x h) v
  right_inv := fun v => DFunLike.congr_fun (cx_real_chart_deriv_right E M a x h) v
  map_add' := map_add (cxRealChartD E M a x)
  map_smul' := map_smul (cxRealChartD E M a x)
  continuous_toFun := (cxRealChartD E M a x).continuous
  continuous_invFun := (cxRealChartDInv E M a x).continuous

theorem cx_actual_chart_deriv_equiv_forward (a x : M) (h : x ∈ (chartAt E a).source) :
    (cxNativeRealChartDerivEquiv E M a x h).toContinuousLinearMap = cxRealChartD E M a x :=
  rfl

theorem cx_actual_chart_deriv_equiv_inverse (a x : M) (h : x ∈ (chartAt E a).source) :
    (cxNativeRealChartDerivEquiv E M a x h).symm.toContinuousLinearMap = cxRealChartDInv E M a x :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem cx_real_chart_overlap_fderiv (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x) =
      (cxRealChartD E M b x).comp (cxRealChartDInv E M a x) := by
  have ha' : x ∈ (extChartAt IR a).source := by rwa [extChartAt_source]
  have hrange : Set.range (IR : E → E) = Set.univ := by
    rw [modelWithCornersSelf_coe, Set.range_id]
  have hinv := mdifferentiableWithinAt_extChartAt_symm (I := IR) (x := a) ((extChartAt IR a).map_source ha')
  rw [hrange, mdifferentiableWithinAt_univ] at hinv
  have hround : (extChartAt IR a).symm (extChartAt IR a x) = x := (extChartAt IR a).left_inv ha'
  have hforward : MDifferentiableAt IR IR (extChartAt IR b) ((extChartAt IR a).symm (extChartAt IR a x)) := by
    apply mdifferentiableAt_extChartAt
    rwa [hround]
  have hcomp := mfderiv_comp (extChartAt IR a x) hforward hinv
  let D : M → (E →L[ℝ] E) := fun y => mfderiv IR IR (extChartAt IR b) y
  have hpoint := congrArg D hround
  change (mfderiv IR IR (extChartAt IR b) ((extChartAt IR a).symm (extChartAt IR a x)) :
    E →L[ℝ] E) = cxRealChartD E M b x at hpoint
  rw [← cx_actual_atlas_overlap_real_formula E M a b, mfderiv_eq_fderiv, hpoint] at hcomp
  change (fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (extChartAt IR a x) : E →L[ℝ] E) =
    (cxRealChartD E M b x).comp (mfderiv IR IR (extChartAt IR a).symm (extChartAt IR a x)) at hcomp
  have hv := congrFun (cx_real_extended_chart_function E M a) x
  simpa only [cxRealChartDInv, hrange, mfderivWithin_univ, hv] using hcomp

theorem cx_chart_overlap_restrict_complex_at_actual_point (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    (cxRealChartD E M b x).comp (cxRealChartDInv E M a x) =
      (fderiv ℂ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)).restrictScalars ℝ :=
  (cx_real_chart_overlap_fderiv E M a b x ha hb).symm.trans
    ((cx_actual_overlap_differentiable E M ha hb).fderiv_restrictScalars ℝ)

theorem cx_chart_overlap_real_linear_commutes_J (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) (v : E) :
    let L := (cxRealChartD E M b x).comp (cxRealChartDInv E M a x)
    L (cxAtlasModelJ E v) = cxAtlasModelJ E (L v) := by
  dsimp only
  rw [cx_chart_overlap_restrict_complex_at_actual_point E M a b x ha hb]
  exact map_smul (fderiv ℂ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)) Complex.I v

theorem cx_chart_overlap_true_fderiv_commutes_J (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) (v : E) :
    let L := fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)
    L (cxAtlasModelJ E v) = cxAtlasModelJ E (L v) := by
  dsimp only
  rw [cx_real_chart_overlap_fderiv E M a b x ha hb]
  exact cx_chart_overlap_real_linear_commutes_J E M a b x ha hb v

end Atlas

#print axioms cxAtlasModelJ
#print axioms cx_atlas_model_J_value
#print axioms cx_atlas_model_J_square
#print axioms cx_real_chart_deriv_left
#print axioms cx_real_chart_deriv_right
#print axioms cxNativeRealChartDerivEquiv
#print axioms cx_actual_chart_deriv_equiv_forward
#print axioms cx_actual_chart_deriv_equiv_inverse
#print axioms cx_real_chart_overlap_fderiv
#print axioms cx_chart_overlap_restrict_complex_at_actual_point
#print axioms cx_chart_overlap_real_linear_commutes_J
#print axioms cx_chart_overlap_true_fderiv_commutes_J

end CannasHarness.Chapter14ActualComplexification

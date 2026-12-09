import CannasHarness.CodexAIGCChapter22SO3Action
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.Matrix

/-! Cannas da Silva §22.4 physical PDF145:b009: the printed infinitesimal
rotation is the derivative of genuine SO(3) one-parameter matrix subgroups.
No SO(3) manifold model is assumed or installed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient Matrix NormedSpace
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "A" => Matrix (Fin 3) (Fin 3) ℝ

/-- Generator in the standard oriented matrix basis. -/
def axisMatrix (a : V) : A :=
  !![0, -a 2, a 1; a 2, 0, -a 0; -a 1, a 0, 0]

private theorem axis_transpose (a : V) : (axisMatrix a)ᵀ = -axisMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisMatrix]

private theorem axis_mulVec (a x : V) :
    WithLp.toLp 2 (axisMatrix a *ᵥ x.ofLp) = cross a x := by
  ext i
  fin_cases i <;> simp [axisMatrix, cross, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private def R (a : V) (t : ℝ) : A := exp (t • axisMatrix a)

set_option backward.isDefEq.respectTransparency false in
private theorem R_add (a : V) (s t : ℝ) : R a (s+t) = R a s * R a t := by
  unfold R
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl (axisMatrix a)).smul_left s).smul_right t)

private theorem R_zero (a : V) : R a 0 = 1 := by simp [R]

private theorem R_transpose (a : V) (t : ℝ) : (R a t)ᵀ = R a (-t) := by
  have h (M : A) : (exp M)ᵀ = exp Mᵀ := by
    simp_rw [exp_eq_tsum_rat, transpose_tsum, transpose_smul, transpose_pow]
  rw [R, h, transpose_smul, axis_transpose, smul_neg, ← neg_smul]
  rfl

private theorem R_orthogonal (a : V) (t : ℝ) : R a t ∈ orthogonalGroup (Fin 3) ℝ := by
  apply (mem_orthogonalGroup_iff (Fin 3) ℝ).mpr
  rw [R_transpose, ← R_add, add_neg_cancel, R_zero]

private theorem R_det (a : V) (t : ℝ) : (R a t).det = 1 := by
  have h := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp (R_orthogonal a (t/2))
  have hd := congrArg Matrix.det h
  rw [det_mul, det_transpose, det_one] at hd
  conv_lhs => rw [show t = t/2 + t/2 by ring, R_add, det_mul]
  exact hd

/-- The genuine additive real one-parameter subgroup of the actual matrix group. -/
def axisRotation (a : V) (t : ℝ) : SO3 :=
  ⟨R a t, mem_specialOrthogonalGroup_iff.mpr ⟨R_orthogonal a t, R_det a t⟩⟩

theorem axisRotation_zero (a : V) : axisRotation a 0 = 1 :=
  Subtype.ext (R_zero a)

theorem axisRotation_add (a : V) (s t : ℝ) :
    axisRotation a (s+t) = axisRotation a s * axisRotation a t :=
  Subtype.ext (R_add a s t)

private def evalCLM (x : V) : A →L[ℝ] V :=
  ({ toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ x.ofLp)
     map_add' := by intro M N; rw [add_mulVec]; rfl
     map_smul' := by intro t M; rw [smul_mulVec]; rfl } : A →ₗ[ℝ] V).toContinuousLinearMap

/-- The actual derivative of the simultaneous phase rotation at time zero. -/
theorem axisRotation_orbit_hasDerivAt (a : V) (p : P) :
    HasDerivAt (fun t : ℝ ↦ phaseTurn (axisRotation a t) p) (infinitesimal a p) 0 := by
  have h : HasDerivAt (R a) (axisMatrix a) (0 : ℝ) := by
    have he := hasDerivAt_exp_smul_const (axisMatrix a) (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at he
    exact he
  let L : A →L[ℝ] P := (evalCLM p.1).prod (evalCLM p.2)
  have hL := L.hasFDerivAt.comp_hasDerivAt 0 h
  have he : L (axisMatrix a) = infinitesimal a p :=
    Prod.ext (axis_mulVec a p.1) (axis_mulVec a p.2)
  exact he ▸ hL

#print axioms axisRotation
#print axioms axisRotation_add
#print axioms axisRotation_orbit_hasDerivAt
end CannasHarness.Smooth.Ch22AngularMomentum

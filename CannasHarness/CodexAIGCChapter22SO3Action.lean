import CannasHarness.CodexAIGCChapter22AngularMomentum
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Cannas da Silva §22.4 physical PDF145:b009 and 146:b001: the actual
matrix group SO(3), its diagonal linear symplectic action, and equivariance
of the angular momentum in the standard rotating vector coordinates.
No Lie-group manifold structure or infinitesimal comparison is claimed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Matrix BigOperators

namespace CannasHarness.Smooth.Ch22AngularMomentum
open Ch18Gradient Matrix
local notation "V" => Coordinates 3
local notation "P" => Phase 3
local notation "I" => 𝓘(ℝ,P)

abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

private abbrev mat (g : SO3) : Matrix (Fin 3) (Fin 3) ℝ := g.val

def turn (g : SO3) (v : V) : V :=
  WithLp.toLp 2 (mat g *ᵥ v.ofLp)

private theorem turn_one (x : V) : turn 1 x = x := by
  change WithLp.toLp 2 ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x.ofLp) = x
  rw [one_mulVec]

private theorem turn_mul (g h : SO3) (x : V) :
    turn (g*h) x = turn g (turn h x) := by
  change WithLp.toLp 2 ((mat g * mat h) *ᵥ x.ofLp) =
    WithLp.toLp 2 (mat g *ᵥ (mat h *ᵥ x.ofLp))
  rw [mulVec_mulVec]

/-- Simultaneous rotations of position and momentum on canonical R⁶. -/
def phaseTurn (g : SO3) (p : P) : P := (turn g p.1, turn g p.2)

@[reducible] def phaseRotationAction : MulAction SO3 P where
  smul := phaseTurn
  one_smul p := Prod.ext (turn_one p.1) (turn_one p.2)
  mul_smul g h p := Prod.ext (turn_mul g h p.1) (turn_mul g h p.2)

private theorem orth (g : SO3) : (mat g)ᵀ * mat g = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.property).1

private theorem determinant (g : SO3) : (mat g).det = 1 :=
  (mem_specialOrthogonalGroup_iff.mp g.property).2

private theorem dot_preserve (g : SO3) (u v : V) :
    (turn g u).ofLp ⬝ᵥ (turn g v).ofLp = u.ofLp ⬝ᵥ v.ofLp := by
  change (mat g *ᵥ u.ofLp) ⬝ᵥ (mat g *ᵥ v.ofLp) = _
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, orth g, vecMul_one]

private def threeRows (u v w : V) : Matrix (Fin 3) (Fin 3) ℝ := ![u.ofLp,v.ofLp,w.ofLp]

private theorem threeRows_turn (g : SO3) (u v w : V) :
    threeRows (turn g u) (turn g v) (turn g w) = threeRows u v w * (mat g)ᵀ := by
  ext i j
  have row (x : V) :
      (turn g x).ofLp j = ∑ k, x.ofLp k * (mat g)ᵀ k j := by
    change (mat g *ᵥ x.ofLp) j = _
    rw [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  fin_cases i <;> rw [mul_apply] <;> exact row _

private theorem triple_eq_det (u v w : V) :
    u.ofLp ⬝ᵥ (cross v w).ofLp = (threeRows u v w).det := by
  rw [det_fin_three, dotProduct, Fin.sum_univ_three]
  simp only [cross, threeRows, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead, Function.comp_apply, Fin.succ_zero_eq_one]
  ring

private theorem triple_preserve (g : SO3) (u v w : V) :
    (turn g u).ofLp ⬝ᵥ (cross (turn g v) (turn g w)).ofLp =
      u.ofLp ⬝ᵥ (cross v w).ofLp := by
  rw [triple_eq_det, triple_eq_det, threeRows_turn, det_mul, det_transpose, determinant, mul_one]

/-- Orientation-preserving orthogonal matrices transport the cross
product with positive sign. -/
theorem cross_turn (g : SO3) (v w : V) :
    cross (turn g v) (turn g w) = turn g (cross v w) := by
  have hall (u : V) : u.ofLp ⬝ᵥ (cross (turn g v) (turn g w)).ofLp =
      u.ofLp ⬝ᵥ (turn g (cross v w)).ofLp := by
    have h : turn g (turn g⁻¹ u) = u := by
      rw [← turn_mul, mul_inv_cancel, turn_one]
    calc
      _ = (turn g⁻¹ u).ofLp ⬝ᵥ (cross v w).ofLp := by
        simpa only [h] using triple_preserve g (turn g⁻¹ u) v w
      _ = _ := by simpa only [h] using (dot_preserve g (turn g⁻¹ u) (cross v w)).symm
  ext i
  simpa only [single_one_dotProduct] using hall (WithLp.toLp 2 (Pi.single i 1))

/-- Exact angular-momentum equivariance in the rotating vector model. -/
theorem angularMomentum_turn_vector (g : SO3) (p : P) :
    cross (phaseTurn g p).1 (phaseTurn g p).2 = turn g (cross p.1 p.2) :=
  cross_turn g p.1 p.2

private theorem standardValue_turn (g : SO3) (u v : P) :
    standardFormValue (phaseTurn g u) (phaseTurn g v) = standardFormValue u v := by
  unfold standardFormValue
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (dot_preserve g u.1 v.2) (dot_preserve g v.1 u.2)

theorem phaseTurn_preserves_native_form (g : SO3) (p u v : P) :
    Form.eval₂ (canonicalEuclideanForm 3) (phaseTurn g p) (phaseTurn g u) (phaseTurn g v) =
    Form.eval₂ (canonicalEuclideanForm 3) p u v := by
  rw [canonicalEuclideanForm_eval, canonicalEuclideanForm_eval, standardValue_turn]

/-- The evaluated covector transforms by inverse rotation of its argument. -/
theorem angularMomentum_turn_dual (g : SO3) (p : P) (a : V) :
    angularMomentum (phaseTurn g p) a = angularMomentum p (turn g⁻¹ a) := by
  have h : turn g (turn g⁻¹ a) = a := by
    rw [← turn_mul, mul_inv_cancel, turn_one]
  rw [angularMomentum_component, angularMomentum_component, angularMomentum_turn_vector]
  exact (congrArg (fun u : V ↦ (turn g (cross p.1 p.2)).ofLp ⬝ᵥ u.ofLp) h).symm.trans
    (dot_preserve g (cross p.1 p.2) (turn g⁻¹ a))

private def turnCLM (g : SO3) : V →L[ℝ] V :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  (e.symm.toLinearMap.comp ((mat g).mulVecLin.comp e.toLinearMap)).toContinuousLinearMap

private def phaseTurnCLM (g : SO3) : P →L[ℝ] P :=
  ((turnCLM g).comp (ContinuousLinearMap.fst ℝ V V)).prod
    ((turnCLM g).comp (ContinuousLinearMap.snd ℝ V V))

/-- Fixed rotations are genuine diffeomorphisms of canonical Euclidean phase space. -/
def phaseTurnDiffeomorph (g : SO3) : P ≃ₘ⟮I, I⟯ P where
  toFun := phaseTurn g
  invFun := phaseTurn g⁻¹
  left_inv p := by
    change (turn g⁻¹ (turn g p.1), turn g⁻¹ (turn g p.2)) = p
    rw [← turn_mul, ← turn_mul, inv_mul_cancel, turn_one, turn_one]
  right_inv p := by
    change (turn g (turn g⁻¹ p.1), turn g (turn g⁻¹ p.2)) = p
    rw [← turn_mul, ← turn_mul, mul_inv_cancel, turn_one, turn_one]
  contMDiff_toFun := (phaseTurnCLM g).contDiff.contMDiff
  contMDiff_invFun := (phaseTurnCLM g⁻¹).contDiff.contMDiff

/-- Every actual matrix action slice preserves the native pullback form. -/
theorem phaseTurnDiffeomorph_symplectic (g : SO3) :
    IsSymplectomorphism (canonicalEuclideanSymplectic 3) (canonicalEuclideanSymplectic 3)
      (phaseTurnDiffeomorph g) := by
  unfold IsSymplectomorphism
  funext p
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  let L : P →L[ℝ] P := phaseTurnCLM g
  have hd : (mfderiv I I (phaseTurn g) p : P →L[ℝ] P) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  let A : P [⋀^Fin 2]→L[ℝ] ℝ := canonicalEuclideanForm 3 (phaseTurn g p)
  let B : P [⋀^Fin 2]→L[ℝ] ℝ := canonicalEuclideanForm 3 p
  change A ((show P →L[ℝ] P from mfderiv I I (phaseTurn g) p) ∘ v) = B v
  rw [hd]
  have hc : L ∘ v = ![L (v 0), L (v 1)] := by funext j; fin_cases j <;> rfl
  rw [hc, hv]
  exact phaseTurn_preserves_native_form g p (v 0) (v 1)

#print axioms angularMomentum_turn_dual
#print axioms phaseTurnDiffeomorph_symplectic

#print axioms phaseRotationAction
#print axioms cross_turn
#print axioms angularMomentum_turn_vector
#print axioms phaseTurn_preserves_native_form
end CannasHarness.Smooth.Ch22AngularMomentum

import CannasHarness.CodexAIGCContact
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! The actual Reeb splitting on each native tangent fiber.
This is an energy prerequisite, not a periodic-orbit existence result. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferEnergy

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

private def oneCovector (a : E [⋀^Fin 1]→L[ℝ]ℝ) : E →L[ℝ]ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm a

private theorem oneCovector_eval (a : E [⋀^Fin 1]→L[ℝ]ℝ) (v : E) :
    oneCovector a v = a ![v] := by
  change a (fun _=>v) = a ![v]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The projection onto the contact plane along the given Reeb line. -/
def reebProjection (α : Form E M 1) (R : SmoothVectorField E M) (p : M) :
    E →L[ℝ]E :=
  ContinuousLinearMap.id ℝ E - (oneCovector (E:=E) (α p)).smulRight (show E from R.atPoint p)

theorem reebProjection_apply (α : Form E M 1) (R : SmoothVectorField E M) (p : M) (v : E) :
    reebProjection α R p v = v - Form.eval₁ α p v • (show E from R.atPoint p) := by
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  let r : E := R.atPoint p
  have hB : oneCovector B v = Form.eval₁ α p v := oneCovector_eval B v
  change (ContinuousLinearMap.id ℝ E - (oneCovector B).smulRight r) v =
    v - Form.eval₁ α p v • r
  rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hB]

theorem reebProjection_in_contact_plane
    (α : Form E M 1) (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (p : M) (v : E) : Form.eval₁ α p (reebProjection α R p v) = 0 := by
  let B : E [⋀^Fin 1]→L[ℝ]ℝ := α p
  let r : E := R.atPoint p
  have hOne : oneCovector B r = 1 := by
    rw [oneCovector_eval B]
    exact (hR p).1
  rw [reebProjection_apply]
  change B ![v - (B ![v]) • r] = 0
  rw [← oneCovector_eval B, map_sub, map_smul, hOne, smul_eq_mul, mul_one,
    oneCovector_eval B v, sub_self]

private theorem alt_pair_swap (B : E [⋀^Fin 2]→L[ℝ]ℝ) (v w : E) :
    B ![v,w] = -B ![w,v] := by
  have htuple : (![w,v] : Fin 2→E) ∘ Equiv.swap 0 1 = ![v,w] := by
    funext i
    fin_cases i <;> rfl
  have h := B.toAlternatingMap.map_swap (![w,v] : Fin 2→E) (show (0 : Fin 2)≠1 by decide)
  change B ((![w,v] : Fin 2→E) ∘ Equiv.swap 0 1) = -B ![w,v] at h
  rw [htuple] at h
  exact h

private theorem alt_pair_sub_smul_left (B : E [⋀^Fin 2]→L[ℝ]ℝ)
    (v r w : E) (c : ℝ) : B ![v-c•r,w] = B ![v,w] - c * B ![r,w] := by
  change B.curryLeft (v-c•r) ![w] = B.curryLeft v ![w] - c * B.curryLeft r ![w]
  rw [map_sub, map_smul, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]

/-- Inserting the true Reeb projection into both slots of dα does not
change its value, by the normalized intrinsic Reeb equations. -/
theorem exterior_eq_on_reeb_projected_pair (α : Form E M 1) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (p : M) (v w : E) :
    Form.eval₂ (Form.exteriorDerivative α) p v w =
      Form.eval₂ (Form.exteriorDerivative α) p (reebProjection α R p v)
        (reebProjection α R p w) := by
  let D : E [⋀^Fin 2]→L[ℝ]ℝ := Form.exteriorDerivative α p
  have hL (x y : E) : D ![reebProjection α R p x,y] = D ![x,y] := by
    have hZ : D ![R.atPoint p,y] = 0 := (hR p).2 y
    rw [reebProjection_apply α R p x, alt_pair_sub_smul_left, hZ, mul_zero, sub_zero]
  change D ![v,w] = D ![reebProjection α R p v,reebProjection α R p w]
  calc
    _ = D ![reebProjection α R p v,w] := (hL v w).symm
    _ = -D ![w,reebProjection α R p v] := alt_pair_swap _ _ _
    _ = -D ![reebProjection α R p w,reebProjection α R p v] :=
      congrArg Neg.neg (hL w _).symm
    _ = _ := (alt_pair_swap _ _ _).symm

#print axioms reebProjection_in_contact_plane
#print axioms exterior_eq_on_reeb_projected_pair
end CannasHarness.Smooth.Ch11HoferEnergy

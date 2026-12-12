import CannasHarness.Chapter26ActualHW20HomogeneousCurvature
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-! True dehomogenization on every nonzero pivot domain, its actual
complex and real Fréchet derivatives, and the exact normalized pivot. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)

def bookPivotDrop (i : Fin (n+1)) : E →L[ℂ] A :=
  ({toFun := fun z => WithLp.toLp 2 (fun j : Fin n => z (i.succAbove j))
    map_add' := by intro u v; rfl
    map_smul' := by intro c v; rfl} : E →ₗ[ℂ] A).toContinuousLinearMap

@[simp] theorem bookPivotDrop_apply (i : Fin (n+1)) (z : E) (j : Fin n) :
    bookPivotDrop i z j = z (i.succAbove j) := rfl

def bookPivotNormalize (i : Fin (n+1)) (z : E) : E := (z i)⁻¹ • z

def bookDehomog (i : Fin (n+1)) (z : E) : A := bookPivotDrop i (bookPivotNormalize i z)

@[simp] theorem bookDehomog_apply (i : Fin (n+1)) (z : E) (j : Fin n) :
    bookDehomog i z j = z (i.succAbove j) / z i := by
  change (z i)⁻¹ * z (i.succAbove j) = _
  rw [div_eq_mul_inv,mul_comm]

theorem bookPivotNormalize_pivot (i : Fin (n+1)) (z : E) (hi : z i ≠ 0) :
    bookPivotNormalize i z i = 1 := by
  change (z i)⁻¹*z i = 1
  rw [inv_mul_cancel₀ hi]

def bookPivotNormalizeD (i : Fin (n+1)) (z : E) : E →L[ℂ] E :=
  (z i)⁻¹ • ContinuousLinearMap.id ℂ E +
    ((toSpanSingleton ℂ (-((z i)^2)⁻¹)).comp (EuclideanSpace.proj i)).smulRight z

theorem bookPivotNormalize_hasFDerivAt (i : Fin (n+1)) (z : E) (hi : z i ≠ 0) :
    HasFDerivAt (bookPivotNormalize i) (bookPivotNormalizeD i z) z := by
  have hi' := (hasFDerivAt_inv (x := z i) hi).comp z
    (EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt
  exact hi'.smul (hasFDerivAt_id z)

theorem bookPivotNormalizeD_apply (i : Fin (n+1)) (z u : E) :
    bookPivotNormalizeD i z u = (z i)⁻¹ • (u - (u i / z i) • z) := by
  change (z i)⁻¹ • u + (u i * -((z i)^2)⁻¹) • z = _
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul]
  congr 2
  rw [← inv_pow,div_eq_mul_inv]
  ring

theorem bookPivotNormalizeD_zero_pivot (i : Fin (n+1)) (z u : E) (hi : z i ≠ 0) :
    bookPivotNormalizeD i z u i = 0 := by
  rw [bookPivotNormalizeD_apply]
  change (z i)⁻¹ * (u i - (u i / z i) * z i) = 0
  rw [div_mul_cancel₀ _ hi,sub_self,mul_zero]

theorem bookDehomog_hasFDerivAt (i : Fin (n+1)) (z : E) (hi : z i ≠ 0) :
    HasFDerivAt (bookDehomog i) ((bookPivotDrop i).comp (bookPivotNormalizeD i z)) z :=
  (bookPivotDrop i).hasFDerivAt.comp z (bookPivotNormalize_hasFDerivAt i z hi)

theorem fderiv_bookDehomog_real (i : Fin (n+1)) (z : E) (hi : z i ≠ 0) :
    fderiv ℝ (bookDehomog i) z =
      ((bookPivotDrop i).comp (bookPivotNormalizeD i z)).restrictScalars ℝ :=
  ((bookDehomog_hasFDerivAt i z hi).restrictScalars ℝ).fderiv

theorem fderiv_bookDehomog_real_eval (i : Fin (n+1)) (z u : E) (hi : z i ≠ 0) (j : Fin n) :
    (fderiv ℝ (bookDehomog i) z u) j =
      (u (i.succAbove j) * z i - z (i.succAbove j) * u i) / (z i)^2 := by
  rw [fderiv_bookDehomog_real i z hi]
  change bookPivotNormalizeD i z u (i.succAbove j) = _
  rw [bookPivotNormalizeD_apply]
  change (z i)⁻¹ * (u (i.succAbove j) - (u i / z i) * z (i.succAbove j)) = _
  field_simp [hi]

#print axioms bookDehomog_apply
#print axioms bookPivotNormalize_hasFDerivAt
#print axioms bookPivotNormalizeD_zero_pivot
#print axioms fderiv_bookDehomog_real
#print axioms fderiv_bookDehomog_real_eval
end CannasHarness.Smooth.Ch26HW20Hopf

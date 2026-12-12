import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Module
namespace CannasHarness.Chapter29ActualBookMarkedDualCoordinates
variable {D K : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (R : Basis K ℝ D)

/-- Exact evaluation coordinates of the same original continuous
covector in a supplied marking, with the literal basis-extension
inverse. No arbitrary chosen identification of the dual. -/
def actualBookMarkedDualCoordinates : (D→L[ℝ]ℝ)≃L[ℝ](K→ℝ) :=
  ({
    toFun := fun f k↦f (R k)
    invFun := fun p↦(R.constr ℝ p).toContinuousLinearMap
    left_inv := by
      intro f
      have h : R.constr ℝ (fun k↦f (R k))=f.toLinearMap :=
        R.ext (fun i↦R.constr_basis ℝ _ i)
      exact ContinuousLinearMap.ext (fun x↦DFunLike.congr_fun h x)
    right_inv := by
      intro p
      funext i
      exact R.constr_basis ℝ p i
    map_add' := fun _ _↦rfl
    map_smul' := fun _ _↦rfl
  } : (D→L[ℝ]ℝ)≃ₗ[ℝ](K→ℝ)).toContinuousLinearEquiv

theorem actualBookMarkedDualCoordinates_apply (f : D→L[ℝ]ℝ) (k : K) :
    actualBookMarkedDualCoordinates R f k=f (R k) := rfl

theorem actualBookMarkedDualCoordinates_symm_basis (p : K→ℝ) (k : K) :
    (actualBookMarkedDualCoordinates R).symm p (R k)=p k :=
  R.constr_basis ℝ p k

end CannasHarness.Chapter29ActualBookMarkedDualCoordinates

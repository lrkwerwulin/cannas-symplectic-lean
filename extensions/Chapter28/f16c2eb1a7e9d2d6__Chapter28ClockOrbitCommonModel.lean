import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function
namespace CannasHarness.Chapter28ClockOrbitCommonModel

/-- One model determined by the fixed original scalar-level model.
It depends on that real vector space, not any choice of level point
or its normalized short-clock functional. -/
abbrev ClockOrbitCommonModel (E : Type*) [AddCommGroup E] [Module ℝ E] :=
  Fin (Module.finrank ℝ E - 1) → ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual short clock supplies a functional with value one on
its own velocity; its range therefore has full real rank one. -/
theorem clockOrbitFunctional_ker_finrank_add_one (ℓ : E →L[ℝ] ℝ) (Y : E) (hY : ℓ Y = 1) :
    1 + Module.finrank ℝ ℓ.ker = Module.finrank ℝ E := by
  let f := ℓ.toLinearMap
  have hf : Surjective f := by
    intro t
    exact ⟨t • Y,by simp [f,hY]⟩
  have hR : f.range = ⊤ := LinearMap.range_eq_top.mpr hf
  have hD := f.finrank_range_add_finrank_ker
  rw [hR,finrank_top,Module.finrank_self] at hD
  exact hD

theorem clockOrbitFunctional_ker_finrank (ℓ : E →L[ℝ] ℝ) (Y : E) (hY : ℓ Y = 1) :
    Module.finrank ℝ ℓ.ker = Module.finrank ℝ E - 1 := by
  have h := clockOrbitFunctional_ker_finrank_add_one ℓ Y hY
  omega

/-- This is an actual continuous linear equivalence to the same
model for every short transverse disk on this scalar level.
The equality of dimensions is proved from the individual actual
clock normalization, not an additional hypothesis. -/
def clockOrbitFunctional_modelEquiv (ℓ : E →L[ℝ] ℝ) (Y : E) (hY : ℓ Y = 1) :
    ℓ.ker ≃L[ℝ] ClockOrbitCommonModel E :=
  ContinuousLinearEquiv.ofFinrankEq ((clockOrbitFunctional_ker_finrank ℓ Y hY).trans
    (Module.finrank_fin_fun (R:=ℝ)).symm)

#print axioms clockOrbitFunctional_ker_finrank_add_one
#print axioms clockOrbitFunctional_ker_finrank
#print axioms clockOrbitFunctional_modelEquiv
end CannasHarness.Chapter28ClockOrbitCommonModel

import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.Algebra.Tower

/-! Genuine complex scalar multiplication constructed from a real
linear J with J squared=-1. This is NOT a supplied complex module or
weight decomposition, and it need not preserve an arbitrary old norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace CannasHarness.Chapter28NativeComplexModuleFromJ
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (J : Module.End ℝ V) (hJ : ∀ v : V,J (J v)= -v)

/-- Complex universal property is applied to the ACTUAL native J. -/
def nativeJComplexAlgHom : ℂ→ₐ[ℝ]Module.End ℝ V :=
  Complex.liftAux J (by ext v;exact hJ v)

/-- Actual scalar action is evaluated through this true algebra map. -/
@[implicit_reducible]
def nativeJComplexModule : Module ℂ V := Module.compHom V (nativeJComplexAlgHom J hJ).toRingHom

theorem nativeJComplex_smul_formula (z : ℂ) (v : V) :
    letI : Module ℂ V := nativeJComplexModule J hJ
    z•v=z.re•v+z.im•J v := rfl

theorem nativeJComplex_I_smul (v : V) :
    letI : Module ℂ V := nativeJComplexModule J hJ
    Complex.I•v=J v := by
  letI : Module ℂ V := nativeJComplexModule J hJ
  rw [nativeJComplex_smul_formula]
  simp

/-- The old REAL scalar multiplication remains literally the same;
no silent scalar-restriction diamond is used in the dimension count. -/
@[implicit_reducible]
def nativeJComplexScalarTower :
    letI : Module ℂ V := nativeJComplexModule J hJ
    IsScalarTower ℝ ℂ V := by
  letI : Module ℂ V := nativeJComplexModule J hJ
  apply IsScalarTower.of_algebraMap_smul
  intro r v
  rw [nativeJComplex_smul_formula]
  simp

/-- Any actual real equivalence commuting with J becomes genuinely
complex-linear under the internally constructed scalar action. -/
def nativeComplexLinearEquivOfCommutes (e : V≃ₗ[ℝ]V)
    (hComm : ∀ v : V,e (J v)=J (e v)) :
    letI : Module ℂ V := nativeJComplexModule J hJ
    V≃ₗ[ℂ]V := by
  letI : Module ℂ V := nativeJComplexModule J hJ
  exact {
    toFun := e
    invFun := e.symm
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply
    map_add' := e.map_add
    map_smul' := fun z v ↦ by
      rw [nativeJComplex_smul_formula,nativeJComplex_smul_formula,map_add,map_smul,map_smul,hComm]
      rfl }

/-- EXACT dimension comparison with the ORIGINAL real module. -/
theorem nativeJComplex_finrank [FiniteDimensional ℝ V] :
    letI : Module ℂ V := nativeJComplexModule J hJ
    Module.finrank ℝ V=2*Module.finrank ℂ V := by
  letI : Module ℂ V := nativeJComplexModule J hJ
  letI : IsScalarTower ℝ ℂ V := nativeJComplexScalarTower J hJ
  letI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  have h := Module.finrank_mul_finrank ℝ ℂ V
  rw [Complex.finrank_real_complex] at h
  exact h.symm

end CannasHarness.Chapter28NativeComplexModuleFromJ

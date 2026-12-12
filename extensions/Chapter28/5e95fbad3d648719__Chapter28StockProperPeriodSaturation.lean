import CannasHarness.Chapter28ActualIntegralPeriodBasisExtension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Normed.Module.Basic
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function LinearMap Module
namespace CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28SaturatedIntegralPeriodSplit
open CannasHarness.Chapter28ActualIntegralPeriodBasisExtension

variable {n : ℕ}

/-- Actual coordinate inclusion of the marked ambient integer periods
into the real Lie coordinates. -/
def stockIntegralPeriodCast : (Fin n→ℤ)→ₗ[ℤ](Fin n→ℝ) where
  toFun x i := (x i:ℝ)
  map_add' x y := by
    funext i
    exact Int.cast_add (x i) (y i)
  map_smul' k x := by
    funext i
    change ((k*x i:ℤ):ℝ)=k•(x i:ℝ)
    rw [Int.cast_mul,←Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]

theorem stockIntegralPeriodCast_apply (x : Fin n→ℤ) (i : Fin n) :
    stockIntegralPeriodCast x i=(x i:ℝ) := rfl

theorem stockIntegralPeriodCast_injective :
    Function.Injective (stockIntegralPeriodCast (n:=n)) := by
  intro x y h
  funext i
  exact Int.cast_injective (congrFun h i)

/-- Actual subgroup of the ambient period lattice cut out by the
given real linear stabilizer tangent subspace. -/
def stockProperPeriodSubmodule (P : Submodule ℝ (Fin n→ℝ)) : Submodule ℤ (Fin n→ℤ) :=
  (P.restrictScalars ℤ).comap stockIntegralPeriodCast

theorem stockProperPeriodSubmodule_mem (P : Submodule ℝ (Fin n→ℝ)) (x : Fin n→ℤ) :
    x∈stockProperPeriodSubmodule P ↔ stockIntegralPeriodCast x∈P := Iff.rfl

theorem stockIntegralPeriodCast_scaled (k : ℤ) (x : Fin n→ℤ) :
    stockIntegralPeriodCast (k•x)=(k:ℝ)•stockIntegralPeriodCast x := by
  rw [map_smul,Int.cast_smul_eq_zsmul]

/-- A real stabilizer subspace cuts out a saturated subgroup of the
actual full ambient integer periods, in any dimension/codimension. -/
theorem stockProperPeriodSubmodule_saturated (P : Submodule ℝ (Fin n→ℝ)) :
    periodSaturated (stockProperPeriodSubmodule P) := by
  intro k h0 x hx
  change stockIntegralPeriodCast (k•x)∈P at hx
  rw [stockIntegralPeriodCast_scaled] at hx
  have hn : (k:ℝ)≠0 := Int.cast_ne_zero.mpr h0
  have h := P.smul_mem ((k:ℝ)⁻¹) hx
  rw [smul_smul,inv_mul_cancel₀ hn,one_smul] at h
  exact h

/-- Every prescribed integer basis of the proper marked period
intersection extends to an actual ambient stock-lattice basis. -/
theorem stockProperPeriod_prescribed_basis_extends (P : Submodule ℝ (Fin n→ℝ))
    {I : Type} (b : Basis I ℤ (stockProperPeriodSubmodule P)) :
    ∃ (J : Type) (B : Basis (I⊕J) ℤ (Fin n→ℤ)),∀i : I,B (Sum.inl i)=(b i : Fin n→ℤ) :=
  saturatedPeriod_prescribedBasis_extends (stockProperPeriodSubmodule P) b
    (stockProperPeriodSubmodule_saturated P)
end CannasHarness.Chapter28StockProperPeriodSaturation

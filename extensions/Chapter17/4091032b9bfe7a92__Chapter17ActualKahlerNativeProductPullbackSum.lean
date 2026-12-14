import CannasHarness.Chapter17ActualKahlerGeneralClosedExterior
import CannasHarness.Chapter14ActualNativeHolomorphicH11Pullback
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The actual original product Kähler form is the sum of the two
honest native projection pullbacks, not a disjoint chart formula.
The product keeps the original actual E × F model and atlas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1690000
noncomputable section

open ChartedSpace Module Set
open scoped Manifold ContDiff TensorProduct CannasHarness.Ch17ActualKahlerProduct
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

section Product
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "PC" => 𝓘(ℂ,E × F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)
local notation "PR" => 𝓘(ℝ,E × F)

local instance : IsManifold PC ∞ (M × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := IC) (I' := JC) M N

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ F] [CompleteSpace F]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem cx_kahler_product_fst_holomorphic : ContMDiff PC IC ∞ (@Prod.fst M N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [FiniteDimensional ℝ E] [CompleteSpace E] [FiniteDimensional ℝ F] [CompleteSpace F]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem cx_kahler_product_snd_holomorphic : ContMDiff PC JC ∞ (@Prod.snd M N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ N] in
theorem cx_kahler_product_actual_intrinsic_pullback_sum
    (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) :
    cxKahlerGeneralIntrinsic (nativeProductKahler K L) =
      cxNativeFieldPull (E × F) (M × N) E M Prod.fst (cxKahlerGeneralIntrinsic K) +
      cxNativeFieldPull (E × F) (M × N) F N Prod.snd (cxKahlerGeneralIntrinsic L) := by
  funext p
  apply actualAltTwo_ext_of_realLifts
  intro u v
  let t := altTwoArgs u v
  let a := cxKahlerGeneralIntrinsic K
  let b := cxKahlerGeneralIntrinsic L
  let c := cxKahlerGeneralIntrinsic (nativeProductKahler K L)
  let P := TangentSpace PR p
  let d₁ := mfderiv PR IR (@Prod.fst M N) p
  let d₂ := mfderiv PR JR (@Prod.snd M N) p
  have ht : (fun j => realLift P (t j)) = altTwoArgs (realLift P u) (realLift P v) := by
    funext j
    fin_cases j <;> rfl
  change c p (altTwoArgs (realLift P u) (realLift P v)) =
    (cxNativeFieldPull (E × F) (M × N) E M Prod.fst a p +
      cxNativeFieldPull (E × F) (M × N) F N Prod.snd b p)
      (altTwoArgs (realLift P u) (realLift P v))
  rw [← ht,AlternatingMap.add_apply]
  have h₁ := cx_native_field_pull_on_pure_tensors (E × F) (M × N) E M Prod.fst a p (fun _ => 1) t
  have h₂ := cx_native_field_pull_on_pure_tensors (E × F) (M × N) F N Prod.snd b p (fun _ => 1) t
  change cxNativeFieldPull (E × F) (M × N) E M Prod.fst a p (fun j => realLift P (t j)) =
    a p.1 (fun j => realLift (TangentSpace IR p.1) (d₁ (t j))) at h₁
  change cxNativeFieldPull (E × F) (M × N) F N Prod.snd b p (fun j => realLift P (t j)) =
    b p.2 (fun j => realLift (TangentSpace JR p.2) (d₂ (t j))) at h₂
  rw [h₁,h₂]
  have hc := cx_kahler_general_intrinsic_on_real (nativeProductKahler K L) p t
  have ha := cx_kahler_general_intrinsic_on_real K p.1 (fun j => d₁ (t j))
  have hb := cx_kahler_general_intrinsic_on_real L p.2 (fun j => d₂ (t j))
  have hSum : ((nativeProductKahler K L).omega p u v : ℂ) =
      (K.omega p.1 (d₁ u) (d₁ v) : ℂ) + (L.omega p.2 (d₂ u) (d₂ v) : ℂ) := by
    rw [show d₁ = ContinuousLinearMap.fst ℝ E F from nativeKahlerProduct_fst_derivative p,
      show d₂ = ContinuousLinearMap.snd ℝ E F from nativeKahlerProduct_snd_derivative p,
      nativeProductKahler_omega_exact K L p u v,Complex.ofReal_add]
    rfl
  exact hc.trans (hSum.trans (congrArg₂ (· + ·) ha hb).symm)

theorem cx_kahler_product_actual_eleven_pullback_sum
    (K : NativeKahlerTensor E M) (L : NativeKahlerTensor F N) :
    cxKahlerGeneralEleven (nativeProductKahler K L) =
      cxActualNativePullbackTwoType (E × F) (M × N) E M Prod.fst
        (cx_kahler_product_fst_holomorphic (E := E) (M := M) (F := F) (N := N))
        (1 : Fin 3) (cxKahlerGeneralEleven K) +
      cxActualNativePullbackTwoType (E × F) (M × N) F N Prod.snd
        (cx_kahler_product_snd_holomorphic (E := E) (M := M) (F := F) (N := N))
        (1 : Fin 3) (cxKahlerGeneralEleven L) :=
  Subtype.ext (cx_kahler_product_actual_intrinsic_pullback_sum K L)

end Product

#print axioms cx_kahler_product_fst_holomorphic
#print axioms cx_kahler_product_snd_holomorphic
#print axioms cx_kahler_product_actual_intrinsic_pullback_sum
#print axioms cx_kahler_product_actual_eleven_pullback_sum

end CannasHarness.Chapter17ActualKahlerGlobal

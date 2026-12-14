import CannasHarness.Chapter17ActualKahlerRealPairingScalarExtension
import CannasHarness.Chapter16ActualKahlerIntrinsicFormBridge

/-! The same original real tensor on each genuine tangent fiber,
without choosing complex coordinate dimension or reindexing an
actual product. On the already checked coordinate model it agrees
with the previous intrinsic bridge. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1510000
noncomputable section

open ChartedSpace Module Set
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter17ActualKahlerGlobal
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification
open Chapter16ActualKahlerBridge

section General
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

theorem cx_kahler_general_analytic_smooth (K : NativeKahlerTensor E M) : IsManifold IC ∞ M := by
  letI : IsManifold IC ω M := K.complexAtlas
  exact IsManifold.of_le le_top

def cxKahlerGeneralIntrinsic (K : NativeKahlerTensor E M) : cxNativeAltField E M 2 :=
  fun x => cxKahlerRealAltExtension (V := E)
    (cxKahlerRealPairingAsLinear (V := E) (K.omega x : RealPairing E))

theorem cx_kahler_general_intrinsic_on_real (K : NativeKahlerTensor E M) (x : M)
    (v : Fin 2 → TangentSpace IR x) :
    cxKahlerGeneralIntrinsic K x (fun i => realLift (TangentSpace IR x) (v i)) =
      (K.omega x (v 0) (v 1) : ℂ) := by
  let B := cxKahlerRealPairingAsLinear (V := E) (K.omega x : RealPairing E)
  let u : Fin 2 → E := v
  have hu : (fun i => realLift E (u i)) = altTwoArgs (realLift E (u 0)) (realLift E (u 1)) := by
    funext i
    fin_cases i <;> rfl
  change cxKahlerRealAltExtension B (fun i => realLift E (u i)) = _
  rw [hu]
  have hs (p q : E) : B p q = - B q p := K.skew x p q
  exact cx_kahler_real_alt_extension_on_real (V := E) B hs (u 0) (u 1)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
theorem cx_kahler_general_chart_inverse (a x : M) :
    cxRealChartDInv E M a x = mfderiv IR IR ((chartAt E a).symm : E → M) (chartAt E a x) := by
  have hU : Set.range (IR : E → E) = Set.univ := by rw [modelWithCornersSelf_coe, Set.range_id]
  change mfderivWithin IR IR (((extChartAt IR a).symm) : E → M) (Set.range IR)
    ((extChartAt IR a : M → E) x) = _
  rw [hU, mfderivWithin_univ]
  have hf := mfderiv_congr (I := IR) (I' := IR) (x := (extChartAt IR a : M → E) x)
    (cx_real_extended_chart_inverse_function E M a)
  have hz := mfderiv_congr_point (I := IR) (I' := IR) (f := ((chartAt E a).symm : E → M))
    (congrFun (cx_real_extended_chart_function E M a) x)
  exact hf.trans hz

theorem cx_kahler_general_intrinsic_chart_on_real (K : NativeKahlerTensor E M)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) (v : Fin 2 → E) :
    cxActualAtlasFormInChart E M a (cxKahlerGeneralIntrinsic K) z (fun i => realLift E (v i)) =
      (nativeChartPairing K.omega a z (v 0) (v 1) : ℂ) := by
  let c := chartAt E a
  let x := c.symm z
  let L := cxRealChartDInv E M a x
  change cxAltRealPull L.toLinearMap (cxKahlerGeneralIntrinsic K x) (fun i => realLift E (v i)) = _
  have h := cx_alt_real_pull_tmul L.toLinearMap (cxKahlerGeneralIntrinsic K x) (fun _ => 1) v
  change cxAltRealPull L.toLinearMap (cxKahlerGeneralIntrinsic K x) (fun i => realLift E (v i)) =
    cxKahlerGeneralIntrinsic K x (fun i => realLift (TangentSpace IR x) (L (v i))) at h
  rw [h,cx_kahler_general_intrinsic_on_real]
  have hL := cx_kahler_general_chart_inverse (E := E) a x
  have hz' : chartAt E a x = z := c.right_inv hz
  rw [hz'] at hL
  change (K.omega x (L (v 0)) (L (v 1)) : ℂ) =
    (K.omega x (mfderiv IR IR c.symm z (v 0)) (mfderiv IR IR c.symm z (v 1)) : ℂ)
  rw [show L = _ from hL]
  rfl

theorem cx_kahler_general_atlas_J_same [CompleteSpace E] (K : NativeKahlerTensor E M)
    (x : M) (v : TangentSpace IR x) :
    letI : IsManifold IC ∞ M := cx_kahler_general_analytic_smooth K
    cxInducedComplexAtlasJ E M x v = tangentJ x v := by
  letI : IsManifold IC ω M := K.complexAtlas
  have hx := mem_chart_source E x
  let D := cxNativeRealChartDerivEquiv E M x x hx
  apply D.injective
  change cxRealChartD E M x x (cxInducedComplexAtlasJ E M x v) =
    cxRealChartD E M x x (tangentJ x v)
  rw [cx_complex_chart_induces_same_native_J E M x x hx]
  have hD : cxRealChartD E M x x = mfderiv IR IR (chartAt E x : M → E) x :=
    mfderiv_congr (I := IR) (I' := IR) (x := x) (cx_real_extended_chart_function E M x)
  have h := tangentJ_actual_chart (ChartedSpace.chart_mem_atlas x) hx v
  have h₁ := congrArg (fun (D : E →L[ℝ] E) => D v) hD
  have h₂ := congrArg (fun (D : E →L[ℝ] E) => D (tangentJ x v)) hD
  exact (congrArg (cxAtlasModelJ E) h₁).trans (h.symm.trans h₂.symm)

end General

section ExactPrior
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
  [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]
local notation "V" => KahlerCoord n
local notation "IR" => 𝓘(ℝ,V)

theorem cx_kahler_general_intrinsic_agrees_exact_coordinate_bridge (K : NativeKahlerTensor V M) :
    cxKahlerGeneralIntrinsic K = cxActualKahlerIntrinsicForm K := by
  funext x
  apply actualAltTwo_ext_of_realLifts
  intro u v
  let t := altTwoArgs u v
  have ht : (fun i => realLift (TangentSpace IR x) (t i)) =
    altTwoArgs (realLift (TangentSpace IR x) u) (realLift (TangentSpace IR x) v) := by
    funext i
    fin_cases i <;> rfl
  change cxKahlerGeneralIntrinsic K x
    (altTwoArgs (realLift (TangentSpace IR x) u) (realLift (TangentSpace IR x) v)) =
    cxActualKahlerIntrinsicForm K x
      (altTwoArgs (realLift (TangentSpace IR x) u) (realLift (TangentSpace IR x) v))
  rw [← ht,cx_kahler_general_intrinsic_on_real,cx_actual_kahler_intrinsic_on_real]

end ExactPrior

#print axioms cx_kahler_general_analytic_smooth
#print axioms cx_kahler_general_intrinsic_on_real
#print axioms cx_kahler_general_chart_inverse
#print axioms cx_kahler_general_intrinsic_chart_on_real
#print axioms cx_kahler_general_atlas_J_same
#print axioms cx_kahler_general_intrinsic_agrees_exact_coordinate_bridge

end CannasHarness.Chapter17ActualKahlerGlobal

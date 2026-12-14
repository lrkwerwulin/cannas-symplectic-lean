import CannasHarness.Chapter17ActualKahlerRealTypeEleven
import CannasHarness.Chapter14ActualNativeAltChartEquivalence
import CannasHarness.Chapter14ActualComplexAtlasSmoothCoefficients

/-! Intrinsic native complexification of the same Kähler tensor,
on the actual complexified tangent, with the exact legacy real
pairing and exactly the printed ordered chart expression. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1530000
noncomputable section

open ChartedSpace Module Set
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter16ActualKahlerBridge
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "IR" => 𝓘(ℝ,V)

theorem cx_kahler_same_analytic_atlas_smooth (K : NativeKahlerTensor V M) :
    IsManifold 𝓘(ℂ,V) ∞ M := by
  letI : IsManifold 𝓘(ℂ,V) ω M := K.complexAtlas
  exact IsManifold.of_le le_top

theorem cx_kahler_same_true_chart_inverse (a x : M) :
    cxRealChartDInv V M a x = mfderiv IR IR ((chartAt V a).symm : V → M) (chartAt V a x) := by
  have hU : Set.range (IR : V → V) = Set.univ := by rw [modelWithCornersSelf_coe, Set.range_id]
  change mfderivWithin IR IR (((extChartAt IR a).symm) : V → M) (Set.range IR)
    ((extChartAt IR a : M → V) x) = _
  rw [hU, mfderivWithin_univ]
  have hf := mfderiv_congr (I := IR) (I' := IR) (x := (extChartAt IR a : M → V) x)
    (cx_real_extended_chart_inverse_function V M a)
  have hz := mfderiv_congr_point (I := IR) (I' := IR) (f := ((chartAt V a).symm : V → M))
    (congrFun (cx_real_extended_chart_function V M a) x)
  exact hf.trans hz

theorem cx_kahler_same_true_native_J (K : NativeKahlerTensor V M) (x : M) (v : TangentSpace IR x) :
    cxInducedComplexAtlasJ V M x v = tangentJ x v := by
  letI : IsManifold 𝓘(ℂ,V) ω M := K.complexAtlas
  have hx := mem_chart_source V x
  let D := cxNativeRealChartDerivEquiv V M x x hx
  apply D.injective
  change cxRealChartD V M x x (cxInducedComplexAtlasJ V M x v) =
    cxRealChartD V M x x (tangentJ x v)
  rw [cx_complex_chart_induces_same_native_J V M x x hx]
  have hD : cxRealChartD V M x x = mfderiv IR IR (chartAt V x : M → V) x :=
    mfderiv_congr (I := IR) (I' := IR) (x := x) (cx_real_extended_chart_function V M x)
  have h := tangentJ_actual_chart (ChartedSpace.chart_mem_atlas x) hx v
  have h₁ := congrArg (fun (D : V →L[ℝ] V) => D v) hD
  have h₂ := congrArg (fun (D : V →L[ℝ] V) => D (tangentJ x v)) hD
  exact (congrArg (cxAtlasModelJ V) h₁).trans (h.symm.trans h₂.symm)

variable [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]

/-- Use the actual derivative inverse at each center, not a supplied
chart-independent section. Its evaluations below show that this is
the original Kähler tensor at each tangent fiber. -/
def cxActualKahlerIntrinsicForm (K : NativeKahlerTensor V M) : cxNativeAltField V M 2 :=
  fun x => (cxActualNativeAltChartEquiv V M 2 x x (mem_chart_source V x)).symm
    (nativeBookKahlerComplexification K x (chartAt V x x))

theorem cx_actual_kahler_intrinsic_on_real (K : NativeKahlerTensor V M) (x : M)
    (u : Fin 2 → TangentSpace IR x) :
    cxActualKahlerIntrinsicForm K x (fun i => realLift (TangentSpace IR x) (u i)) =
      (K.omega x (u 0) (u 1) : ℂ) := by
  let c := chartAt V x
  let D := cxRealChartD V M x x
  let A := nativeBookKahlerComplexification K x (c x)
  have hx := mem_chart_source V x
  change (cxActualNativeAltChartEquiv V M 2 x x hx).symm A
    (fun i => realLift (TangentSpace IR x) (u i)) = _
  rw [cx_actual_native_alt_chart_equiv_inverse]
  have hp := cx_alt_real_pull_tmul D.toLinearMap A (fun _ => 1) u
  change cxAltRealPull D.toLinearMap A (fun i => realLift (TangentSpace IR x) (u i)) =
    A (fun i => realLift V (D (u i))) at hp
  rw [hp]
  have hargs : (fun i => realLift V (D (u i))) =
      altTwoArgs (realLift V (D (u 0))) (realLift V (D (u 1))) := by
    funext i
    fin_cases i <;> rfl
  rw [hargs]
  change altTwoEval A (realLift V (D (u 0))) (realLift V (D (u 1))) = _
  rw [nativeBookKahlerComplexification_actualForm K x (c x) (c.map_source hx)]
  have hD := cx_kahler_same_true_chart_inverse (n := n) x x
  have hround (v : TangentSpace IR x) : cxRealChartDInv V M x x (D v) = v :=
    DFunLike.congr_fun (cx_real_chart_deriv_left V M x x hx) v
  have hRound : c.symm (c x) = x := c.left_inv hx
  change (K.omega (c.symm (c x))
    (mfderiv IR IR c.symm (c x) (D (u 0))) (mfderiv IR IR c.symm (c x) (D (u 1))) : ℂ) = _
  rw [← hD, hRound]
  exact congrArg₂ (fun p q : TangentSpace IR x => (K.omega x p q : ℂ))
    (hround (u 0)) (hround (u 1))

theorem cx_actual_kahler_intrinsic_chart_on_real (K : NativeKahlerTensor V M)
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) (v : Fin 2 → V) :
    cxActualAtlasFormInChart V M a (cxActualKahlerIntrinsicForm K) z
      (fun i => realLift V (v i)) = (nativeChartPairing K.omega a z (v 0) (v 1) : ℂ) := by
  let c := chartAt V a
  let x := c.symm z
  let L := cxRealChartDInv V M a x
  change cxAltRealPull L.toLinearMap (cxActualKahlerIntrinsicForm K x)
    (fun i => realLift V (v i)) = _
  have h := cx_alt_real_pull_tmul L.toLinearMap (cxActualKahlerIntrinsicForm K x) (fun _ => 1) v
  change cxAltRealPull L.toLinearMap (cxActualKahlerIntrinsicForm K x) (fun i => realLift V (v i)) =
    cxActualKahlerIntrinsicForm K x (fun i => realLift (TangentSpace IR x) (L (v i))) at h
  rw [h, cx_actual_kahler_intrinsic_on_real]
  have hL := cx_kahler_same_true_chart_inverse (n := n) a x
  have hz' : chartAt V a x = z := c.right_inv hz
  rw [hz'] at hL
  change (K.omega x (L (v 0)) (L (v 1)) : ℂ) =
    (K.omega x (mfderiv IR IR c.symm z (v 0)) (mfderiv IR IR c.symm z (v 1)) : ℂ)
  rw [show L = _ from hL]
  rfl

theorem cx_actual_kahler_intrinsic_chart_is_printed (K : NativeKahlerTensor V M)
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    cxActualAtlasFormInChart V M a (cxActualKahlerIntrinsicForm K) z =
      nativeBookKahlerComplexification K a z := by
  apply nativeBookKahlerComplexification_unique K a z hz
  intro u v
  have H := cx_actual_kahler_intrinsic_chart_on_real K a z hz (altTwoArgs u v)
  have h : (fun i => realLift V (altTwoArgs u v i)) =
      altTwoArgs (realLift V u) (realLift V v) := by funext i; fin_cases i <;> rfl
  rw [h] at H
  exact H

#print axioms cx_kahler_same_analytic_atlas_smooth
#print axioms cx_kahler_same_true_chart_inverse
#print axioms cx_kahler_same_true_native_J
#print axioms cxActualKahlerIntrinsicForm
#print axioms cx_actual_kahler_intrinsic_on_real
#print axioms cx_actual_kahler_intrinsic_chart_on_real
#print axioms cx_actual_kahler_intrinsic_chart_is_printed

end CannasHarness.Chapter16ActualKahlerBridge

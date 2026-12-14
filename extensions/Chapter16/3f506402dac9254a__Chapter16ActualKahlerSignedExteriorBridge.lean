import CannasHarness.Chapter16ActualKahlerSmoothTypeBridge
import CannasHarness.Chapter17ActualKahlerSeparatePartialClosed
import CannasHarness.Chapter14ActualNativeSmoothExterior
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Exact comparison of the original native signed exterior and
the already accepted ordered Kähler cyclic real derivative, now
for the same intrinsic smooth complexified field in any chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
noncomputable section

open ChartedSpace Module Set Filter
open scoped ContDiff Manifold Topology TensorProduct BigOperators
namespace CannasHarness.Chapter16ActualKahlerBridge
open Ch17ActualKahlerProduct Ch17ActualKahlerChart Ch17KahlerSeparate Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]
local notation "V" => KahlerCoord n
local notation "IR" => 𝓘(ℝ,V)
variable [IsManifold 𝓘(ℂ,KahlerCoord n) ∞ M]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_kahler_chart_real_eval_derivative (K : NativeKahlerTensor V M)
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) (v : Fin 2 → V) (w : V) :
    fderiv ℝ (fun y => cxActualAtlasFormInChart V M a (cxActualKahlerIntrinsicForm K) y
        (fun i => realLift V (v i))) z w =
      (fderiv ℝ (nativeChartPairing K.omega a) z w (v 0) (v 1) : ℂ) := by
  let C := nativeChartPairing K.omega a
  let L := Complex.ofRealCLM.comp (nativeChartBilinearReadout (v 0) (v 1))
  have hC : DifferentiableAt ℝ C z :=
    ((K.smooth a).contDiffAt ((chartAt V a).open_target.mem_nhds hz)).differentiableAt (by simp)
  have he : (fun y => cxActualAtlasFormInChart V M a (cxActualKahlerIntrinsicForm K) y
      (fun i => realLift V (v i))) =ᶠ[𝓝 z] L ∘ C :=
    eventually_of_mem ((chartAt V a).open_target.mem_nhds hz) (fun y hy =>
      cx_actual_kahler_intrinsic_chart_on_real K a y hy v)
  have hL : HasFDerivAt (L : RealPairing V → ℂ) L (C z) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := RealPairing V) (F := ℂ) (x := C z) L
  have hDC : HasFDerivAt C (fderiv ℝ C z) z := hC.hasFDerivAt
  have hComp : HasFDerivAt ((L : RealPairing V → ℂ) ∘ C) (L.comp (fderiv ℝ C z)) z :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := V) (F := RealPairing V) (G := ℂ)
      (f := C) (f' := fderiv ℝ C z) (g := (L : RealPairing V → ℂ)) (g' := L) z hL hDC
  rw [he.fderiv_eq,hComp.fderiv]
  rfl

theorem cx_actual_kahler_d_chart_real_cyclic (K : NativeKahlerTensor V M) (B : Basis κ ℂ (Cx V))
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) (u v w : V) :
    cxActualAtlasFormInChart V M a
      (cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K)).val z
      (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
        (chartCyclicExterior (nativeChartPairing K.omega a) z u v w : ℂ) := by
  rw [cx_actual_smooth_exterior_true_chart V M B a (cxActualNativeKahlerSmoothForm K) z hz]
  let t := kahlerThreeArgs u v w
  let D := fderiv ℝ (nativeChartPairing K.omega a) z
  have ht : (fun i => realLift V (t i)) = kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w) := by
    funext i
    fin_cases i <;> rfl
  rw [← ht]
  have he := cx_actual_chart_signed_exterior_real_lift_formula V M B a
    (cxActualKahlerIntrinsicForm K) (cx_actual_kahler_intrinsic_smooth K) hz t
  change cxActualChartSignedExterior V M B a (cxActualKahlerIntrinsicForm K) z
      (fun i => realLift V (t i)) =
    ∑ i : Fin 3, (-1 : ℂ)^i.val * fderiv ℝ (fun y => cxActualAtlasFormInChart V M a
      (cxActualKahlerIntrinsicForm K) y (fun j => realLift V (t (i.succAbove j)))) z (t i) at he
  change cxActualChartSignedExterior V M B a (cxActualKahlerIntrinsicForm K) z
    (fun i => realLift V (t i)) = _
  calc
    _ = _ := he
    _ = ∑ i : Fin 3, (-1 : ℂ)^i.val *
        (D (t i) (t (i.succAbove 0)) (t (i.succAbove 1)) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun c : ℂ => (-1 : ℂ)^i.val * c)
        (cx_actual_kahler_chart_real_eval_derivative K a z hz (fun j => t (i.succAbove j)) (t i))
    _ = _ := by
      rw [Fin.sum_univ_three]
      change ((-1 : ℂ)^0 * (D u v w : ℂ) + (-1 : ℂ)^1 * (D v u w : ℂ) +
        (-1 : ℂ)^2 * (D w u v : ℂ)) = ((D u v w - D v u w + D w u v : ℝ) : ℂ)
      simp only [pow_zero, pow_one, show (-1 : ℂ)^2 = 1 by norm_num, one_mul, neg_one_mul, Complex.ofReal_add,
        Complex.ofReal_neg, sub_eq_add_neg]

theorem cx_actual_kahler_d_chart_is_prior_signed_exterior (K : NativeKahlerTensor V M)
    (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    cxActualAtlasFormInChart V M a
      (cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K)).val z =
      kahlerActualComplexExterior K a z :=
  kahlerActualComplexExterior_unique K a z hz _
    (cx_actual_kahler_d_chart_real_cyclic K ((Basis.ofVectorSpace ℝ V).baseChange ℂ) a z hz)

theorem cx_actual_kahler_intrinsic_exterior_zero (K : NativeKahlerTensor V M) :
    cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K) = 0 := by
  apply Subtype.ext
  funext x
  let a := x
  let c := chartAt V a
  let Q := cxActualNativeSmoothExterior V M (cxActualNativeKahlerSmoothForm K)
  have hx : x ∈ c.source := mem_chart_source V x
  have hz : c x ∈ c.target := c.map_source hx
  have h : cxActualAtlasFormInChart V M a Q.val (c x) = 0 :=
    (cx_actual_kahler_d_chart_is_prior_signed_exterior K a (c x) hz).trans
      (kahlerActualComplexExterior_zero K a (c x) hz)
  change cxNativeAtlasCoordinates V M a (c.symm (c x)) (Q.val (c.symm (c x))) = 0 at h
  rw [c.left_inv hx] at h
  apply cx_actual_native_alt_chart_coordinates_injective V M 3 a x hx
  change cxNativeAtlasCoordinates V M a x (Q.val x) =
    cxAltRealPull (cxRealChartDInv V M a x).toLinearMap 0
  rw [map_zero]
  exact h

#print axioms cx_actual_kahler_chart_real_eval_derivative
#print axioms cx_actual_kahler_d_chart_real_cyclic
#print axioms cx_actual_kahler_d_chart_is_prior_signed_exterior
#print axioms cx_actual_kahler_intrinsic_exterior_zero

end CannasHarness.Chapter16ActualKahlerBridge

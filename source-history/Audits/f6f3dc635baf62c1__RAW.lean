import CannasHarness.Chapter17ActualKahlerSeparatePartialClosed

/-! Independent original-scope witness: actual manifold chart tensor,
actual real cyclic derivative, genuine type projections, and separate zeros. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

noncomputable section
open Set
open scoped Manifold ContDiff Topology ComplexConjugate TensorProduct BigOperators
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17ActualKahlerChart
open CannasHarness.Chapter14ActualComplexification CannasHarness.Ch17KahlerSeparate

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
local notation "V" => Fin n → ℂ
local notation "J" => modelJ V

theorem raw_original_closed_kahler_actual_separate_differentials
    (K : NativeKahlerTensor V M) (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    (∀ u v w : V,
      let B := nativeChartPairing K.omega a
      kahlerActualComplexExterior K a z (kahlerThreeArgs (realLift V u) (realLift V v) (realLift V w)) =
        ((fderiv ℝ B z u v w - fderiv ℝ B z v u w + fderiv ℝ B z w u v : ℝ) : ℂ)) ∧
    (cxNativeTypeProjection V J kahlerLocalJ_sq (2 : Fin 4) (kahlerActualComplexExterior K a z) =
      kahlerActualPartial K a z) ∧
    (cxNativeTypeProjection V J kahlerLocalJ_sq (1 : Fin 4) (kahlerActualComplexExterior K a z) =
      kahlerActualDbar K a z) ∧
    kahlerActualPartial K a z = 0 ∧ kahlerActualDbar K a z = 0 :=
  ⟨kahlerActualComplexExterior_on_real K a z hz,
   kahlerActualPartial_is_projection K a z,kahlerActualDbar_is_projection K a z,
   kahlerActualSeparate_closed K a z hz⟩

theorem raw_original_signed_coefficient_derivatives_are_real_frechet
    (K : NativeKahlerTensor V M) (a : M) (z u : V) (j k : Fin n) :
    let D := fderiv ℝ (fun y => nativeBookHermitian K a y j k) z
    kahlerDzPart D u = (1/2:ℂ) * (D u - Complex.I * D (J u)) ∧
    kahlerDbarPart D u = (1/2:ℂ) * (D u + Complex.I * D (J u)) :=
  ⟨kahlerDzPart_value _ _,kahlerDbarPart_value _ _⟩

#print axioms raw_original_closed_kahler_actual_separate_differentials
#print axioms raw_original_signed_coefficient_derivatives_are_real_frechet

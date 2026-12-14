import CannasHarness.Chapter17ActualKahlerRealTypeEleven

/-! Independent book-scope witness on the original finite-dimensional
complex atlas, with the literal real restriction, reality, and positivity. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000

noncomputable section
open Set
open scoped Manifold ContDiff Topology ComplexConjugate TensorProduct BigOperators
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17ActualKahlerChart
open CannasHarness.Chapter14ActualComplexification

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]

theorem raw_original_native_real_type11_and_printed_coefficients
    (K : NativeKahlerTensor (Fin n → ℂ) M) (a : M) (z : Fin n → ℂ)
    (hz : z ∈ (chartAt (Fin n → ℂ) a).target) :
    ∃ h : Matrix (Fin n) (Fin n) ℂ, ∃ f : ActualAltTwo (ℂ ⊗[ℝ] (Fin n → ℂ)),
      (∀ j k, conj (h k j) = h j k) ∧
      (∀ u : Fin n → ℂ, u ≠ 0 → 0 < (∑ j, ∑ k, conj (u j) * h j k * u k).re) ∧
      f = (Complex.I / 2) • (∑ j, ∑ k, h j k • nativeKahlerCoordinateWedge j k) ∧
      f ∈ cxNativeWedgeSpan (Fin n → ℂ) (modelJ (Fin n → ℂ)) Complex.I (-Complex.I) ∧
      cxConjAlt (Fin n → ℂ) f = f ∧
      ∀ u v : Fin n → ℂ,
        altTwoEval f (realLift (Fin n → ℂ) u) (realLift (Fin n → ℂ) v) =
          (nativeChartPairing K.omega a z u v : ℂ) := by
  refine ⟨nativeBookHermitian K a z,nativeBookKahlerComplexification K a z,
    nativeBookHermitian_conj K a z,nativeBookHermitian_positive K a z hz,rfl,
    nativeBookKahlerComplexification_type11 K a z,nativeBookKahlerComplexification_real K a z hz,
    nativeBookKahlerComplexification_actualForm K a z hz⟩

theorem raw_h_actual_smooth_coefficients (K : NativeKahlerTensor (Fin n → ℂ) M) (a : M)
    (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => nativeBookHermitian K a z j k) (chartAt (Fin n → ℂ) a).target :=
  nativeBookHermitian_smooth K a j k

#print axioms raw_original_native_real_type11_and_printed_coefficients
#print axioms raw_h_actual_smooth_coefficients

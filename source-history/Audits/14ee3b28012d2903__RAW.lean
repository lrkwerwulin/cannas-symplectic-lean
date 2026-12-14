import CannasHarness.Chapter16ActualKahlerRealTopWedgeComparison

/-! Independent audit: original chart real tensor in the actual
permutation product, the full complex determinant wedge, and positive
orientation on the real chart basis for every complex dimension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

noncomputable section
open Set Function
open scoped Manifold ContDiff BigOperators
open CannasHarness.Ch17ActualKahlerProduct CannasHarness.Ch17ActualKahlerChart
open CannasHarness.Chapter14ActualComplexification CannasHarness.Ch16KahlerTop

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℂ) M]
local notation "V" => Fin n → ℂ
local notation "Slots" => Fin n × Bool

theorem raw_book_full_top_wedge_determinant_and_real_orientation
    (K : NativeKahlerTensor V M) (a : M) (z : V) (hz : z ∈ (chartAt V a).target) :
    (nativeKahlerTrueTopExterior K a z =
      ((Nat.factorial n : ℂ) * (Complex.I/2)^n * (nativeBookHermitian K a z).det) •
        cxDetWedge (kahlerInterleavedCovectors kahlerTopDz kahlerTopDbar)) ∧
    (∀ v : Slots → V,
      nativeKahlerRealTopExterior K a z v =
        ((2:ℝ)^n)⁻¹ * ∑ σ : Equiv.Perm Slots, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j, nativeChartPairing K.omega a z (v (σ (j,false))) (v (σ (j,true)))) ∧
    ((nativeBookHermitian K a z).det.im = 0) ∧
    (nativeKahlerRealTopExterior K a z (kahlerChartComplexOrientationBasis n) =
      (Nat.factorial n : ℝ) * (nativeBookHermitian K a z).det.re) ∧
    (0 < nativeKahlerRealTopExterior K a z (kahlerChartComplexOrientationBasis n)) :=
  ⟨nativeKahlerTrueTopExterior_printed_formula K a z,
    nativeKahlerRealTopExterior_eq_actual_wedge K a z hz,
    (nativeKahler_printed_det_real_positive K a z hz).1,
    nativeKahlerRealTopExterior_frame_value K a z,
    nativeKahlerRealTopExterior_positive_orientation K a z hz⟩

#print axioms raw_book_full_top_wedge_determinant_and_real_orientation

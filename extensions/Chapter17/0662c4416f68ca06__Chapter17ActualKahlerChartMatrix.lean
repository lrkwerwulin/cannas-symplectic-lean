import CannasHarness.Chapter17ActualKahlerChartHermitian
import Mathlib.Data.Matrix.Basic

/-! Literal printed coordinate coefficients, for arbitrary finite
complex dimension and the actual supplied chart tensor. The printed
indices correspond to the conjugate-first Hermitian matrix in the
opposite order. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000

noncomputable section
open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate BigOperators

namespace CannasHarness.Ch17ActualKahlerChart
open Ch17ActualKahlerProduct

abbrev KahlerCoord (n : ℕ) := Fin n → ℂ

def kahlerCoordinate {n : ℕ} (j : Fin n) : KahlerCoord n := Pi.single j 1

theorem kahlerCoordinate_expand {n : ℕ} (z : KahlerCoord n) :
    z = ∑ j, z j • kahlerCoordinate j := by
  ext k
  simp [kahlerCoordinate,Finset.sum_apply,Pi.smul_apply,Pi.single_apply]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (KahlerCoord n) M]

def nativeBookHermitian (K : NativeKahlerTensor (KahlerCoord n) M) (a : M) (z : KahlerCoord n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun j k => nativeChartHermitian K a z (kahlerCoordinate k) (kahlerCoordinate j)

theorem nativeBookHermitian_conj (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (j k : Fin n) :
    conj (nativeBookHermitian K a z k j) = nativeBookHermitian K a z j k :=
  nativeChartHermitian_conj K a z (kahlerCoordinate k) (kahlerCoordinate j)

theorem nativeBookHermitian_smooth (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => nativeBookHermitian K a z j k) (chartAt (KahlerCoord n) a).target :=
  nativeChartHermitian_smooth K a (kahlerCoordinate k) (kahlerCoordinate j)

theorem nativeChartHermitian_sum_right (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u v : KahlerCoord n) :
    nativeChartHermitian K a z u v = ∑ j, v j * nativeChartHermitian K a z u (kahlerCoordinate j) := by
  let L : KahlerCoord n →ₗ[ℂ] ℂ :=
    { toFun := nativeChartHermitian K a z u
      map_add' := nativeChartHermitian_add_right K a z u
      map_smul' := fun b v => nativeChartHermitian_complex_smul_right K a z hz u v b }
  calc
    nativeChartHermitian K a z u v = L v := rfl
    _ = L (∑ j, v j • kahlerCoordinate j) := congrArg L (kahlerCoordinate_expand v)
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]; rfl

theorem nativeChartHermitian_sum_left (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u v : KahlerCoord n) :
    nativeChartHermitian K a z u v =
      ∑ j, conj (u j) * nativeChartHermitian K a z (kahlerCoordinate j) v := by
  calc
    _ = conj (nativeChartHermitian K a z v u) := (nativeChartHermitian_conj K a z u v).symm
    _ = _ := by
      rw [nativeChartHermitian_sum_right K a z hz v u,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul,nativeChartHermitian_conj]

theorem nativeChartHermitian_sum_printed_order (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u v : KahlerCoord n) :
    nativeChartHermitian K a z v u = ∑ j, ∑ k, nativeBookHermitian K a z j k * (u j * conj (v k)) := by
  calc
    _ = ∑ k, conj (v k) * nativeChartHermitian K a z (kahlerCoordinate k) u :=
      nativeChartHermitian_sum_left K a z hz v u
    _ = ∑ k, ∑ j, conj (v k) * (u j * nativeChartHermitian K a z (kahlerCoordinate k) (kahlerCoordinate j)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [nativeChartHermitian_sum_right K a z hz (kahlerCoordinate k) u,Finset.mul_sum]
    _ = ∑ j, ∑ k, conj (v k) * (u j * nativeChartHermitian K a z (kahlerCoordinate k) (kahlerCoordinate j)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      unfold nativeBookHermitian
      ring

def printedKahler2Value (h : Matrix (Fin n) (Fin n) ℂ) (u v : KahlerCoord n) : ℂ :=
  (Complex.I / 2) * ∑ j, ∑ k, h j k * (u j * conj (v k) - v j * conj (u k))

theorem half_I_times_conj_sub (w : ℂ) :
    (Complex.I / 2) * (conj w - w) = (w.im : ℂ) := by
  have hr : (Complex.I / 2).re = 0 := by norm_num [Complex.div_re]
  have hi : (Complex.I / 2).im = 1/2 := by norm_num [Complex.div_im,Complex.normSq_apply]
  apply Complex.ext
  · simp [Complex.mul_re,hr,hi]
    ring
  · simp [Complex.mul_im,hr,hi]

theorem nativeBookHermitian_formula (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u v : KahlerCoord n) :
    printedKahler2Value (nativeBookHermitian K a z) u v =
      (nativeChartPairing K.omega a z u v : ℂ) := by
  unfold printedKahler2Value
  let h := nativeBookHermitian K a z
  have hs : (∑ j, ∑ k, h j k * (u j * conj (v k) - v j * conj (u k))) =
    (∑ j, ∑ k, h j k * (u j * conj (v k))) -
    (∑ j, ∑ k, h j k * (v j * conj (u k))) := by
      simp only [mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ j, ∑ k, nativeBookHermitian K a z j k * (u j * conj (v k) - v j * conj (u k))) =
    (∑ j, ∑ k, nativeBookHermitian K a z j k * (u j * conj (v k))) -
    (∑ j, ∑ k, nativeBookHermitian K a z j k * (v j * conj (u k))) from hs]
  rw [← nativeChartHermitian_sum_printed_order K a z hz u v,
    ← nativeChartHermitian_sum_printed_order K a z hz v u,
    ← nativeChartHermitian_conj K a z v u]
  exact half_I_times_conj_sub (nativeChartHermitian K a z u v)

def printedHermitianQuadratic (h : Matrix (Fin n) (Fin n) ℂ) (u : KahlerCoord n) : ℂ :=
  ∑ j, ∑ k, conj (u j) * h j k * u k

theorem nativeBookHermitian_quadratic_exact (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u : KahlerCoord n) :
    printedHermitianQuadratic (nativeBookHermitian K a z) u =
      nativeChartHermitian K a z (fun j => conj (u j)) (fun j => conj (u j)) := by
  rw [nativeChartHermitian_sum_printed_order K a z hz (fun j => conj (u j)) (fun j => conj (u j))]
  unfold printedHermitianQuadratic
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.conj_conj]
  ring

theorem nativeBookHermitian_positive (K : NativeKahlerTensor (KahlerCoord n) M) (a : M)
    (z : KahlerCoord n) (hz : z ∈ (chartAt (KahlerCoord n) a).target) (u : KahlerCoord n) (hu : u ≠ 0) :
    0 < (printedHermitianQuadratic (nativeBookHermitian K a z) u).re := by
  rw [nativeBookHermitian_quadratic_exact K a z hz]
  apply nativeChartHermitian_positive K a z hz
  intro heq
  apply hu
  funext j
  have h := congrArg (starRingEnd ℂ) (congrFun heq j)
  simpa only [Pi.zero_apply,map_zero,Complex.conj_conj] using h

#print axioms kahlerCoordinate_expand
#print axioms nativeBookHermitian_conj
#print axioms nativeBookHermitian_smooth
#print axioms nativeChartHermitian_sum_right
#print axioms nativeChartHermitian_sum_left
#print axioms nativeChartHermitian_sum_printed_order
#print axioms half_I_times_conj_sub
#print axioms nativeBookHermitian_formula
#print axioms nativeBookHermitian_quadratic_exact
#print axioms nativeBookHermitian_positive

end CannasHarness.Ch17ActualKahlerChart

import CannasHarness.Chapter17ActualNativeSteinPotentialRestriction
import Mathlib.Data.Complex.BigOperators

/-! The printed global real function Σ |z_j|² on the genuine Fin n
complex model. Its true scalar derivative and compact preimages are
proved using the actual finite-product norm, not an assumed exhaustion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
noncomputable section

open Set Function ChartedSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter17ActualEuclideanPotential
open Chapter17ActualKahlerGlobal

abbrev Model (n : ℕ) := Fin n → ℂ

def euclideanPotential (n : ℕ) (z : Model n) : ℝ :=
  ∑ j : Fin n, Complex.normSq (z j)

def euclideanRe {n : ℕ} (j : Fin n) : Model n →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj j)

def euclideanIm {n : ℕ} (j : Fin n) : Model n →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj j)

theorem euclideanPotential_smooth (n : ℕ) : ContDiff ℝ ∞ (euclideanPotential n) := by
  change ContDiff ℝ ∞ (fun z : Model n => ∑ j : Fin n, Complex.normSq (z j))
  apply ContDiff.sum
  intro j _
  exact ((euclideanRe j).contDiff.mul (euclideanRe j).contDiff).add
    ((euclideanIm j).contDiff.mul (euclideanIm j).contDiff)

def euclideanPotentialGradient {n : ℕ} (z : Model n) : Model n →L[ℝ] ℝ :=
  ∑ j : Fin n, ((2*(z j).re) • euclideanRe j + (2*(z j).im) • euclideanIm j)

theorem euclideanPotentialGradient_value {n : ℕ} (z u : Model n) :
    euclideanPotentialGradient z u =
      ∑ j : Fin n, ((2*(z j).re)*(u j).re + (2*(z j).im)*(u j).im) := by
  unfold euclideanPotentialGradient
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

theorem euclideanPotential_hasFDerivAt {n : ℕ} (z : Model n) :
    HasFDerivAt (euclideanPotential n) (euclideanPotentialGradient z) z := by
  unfold euclideanPotential euclideanPotentialGradient
  apply HasFDerivAt.fun_sum
  intro j _
  let l := euclideanRe j
  let m := euclideanIm j
  have a : HasFDerivAt (fun y : Model n => (y j).re) l z := l.hasFDerivAt
  have b : HasFDerivAt (fun y : Model n => (y j).im) m z := m.hasFDerivAt
  have h := (a.mul a).add (b.mul b)
  have he : (z j).re • l + (z j).re • l + ((z j).im • m + (z j).im • m) =
      (2*(z j).re) • l + (2*(z j).im) • m := by
    rw [← add_smul, ← add_smul, two_mul, two_mul]
  change HasFDerivAt (fun y : Model n => (y j).re*(y j).re + (y j).im*(y j).im)
    ((z j).re • l + (z j).re • l + ((z j).im • m + (z j).im • m)) z at h
  rw [he] at h
  exact h

theorem euclideanPotential_complex_derivative {n : ℕ} (z u : Model n) :
    fderiv ℝ (fun y => (euclideanPotential n y : ℂ)) z u =
      (∑ j : Fin n, ((2*(z j).re)*(u j).re + (2*(z j).im)*(u j).im) : ℝ) := by
  have hc : HasFDerivAt (fun y => (euclideanPotential n y : ℂ))
      (Complex.ofRealCLM.comp (euclideanPotentialGradient z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (euclideanPotential_hasFDerivAt z)
  rw [hc.fderiv]
  change (euclideanPotentialGradient z u : ℂ) = _
  rw [euclideanPotentialGradient_value]

def euclideanRealPotential (n : ℕ) : cxNativeRealPotential (Model n) (Model n) :=
  ⟨euclideanPotential n, (euclideanPotential_smooth n).contMDiff⟩

theorem euclideanPotential_compact_preimages (n : ℕ) :
    cxNativePotentialCompactPreimages (euclideanPotential n) := by
  intro s hs
  obtain ⟨b,hb⟩ := hs.bddAbove
  let r := max b 1
  have hr : 0 ≤ r := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_right b 1)
  have hc : IsClosed ((euclideanPotential n) ⁻¹' s) :=
    hs.isClosed.preimage (euclideanPotential_smooth n).continuous
  refine (isCompact_closedBall (0 : Model n) r).of_isClosed_subset hc (fun z hz => ?_)
  rw [Metric.mem_closedBall,dist_zero_right,(pi_norm_le_iff_of_nonneg hr)]
  intro j
  have hj : Complex.normSq (z j) ≤ euclideanPotential n z := by
    apply Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (z k)) (Finset.mem_univ j)
  have hh : ‖z j‖ ^ 2 ≤ r := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hj.trans ((hb hz).trans (le_max_left b 1))
  have h1 : 1 ≤ r := le_max_right b 1
  nlinarith [sq_nonneg (‖z j‖ - 1)]

#print axioms euclideanPotential_smooth
#print axioms euclideanPotential_hasFDerivAt
#print axioms euclideanPotential_complex_derivative
#print axioms euclideanRealPotential
#print axioms euclideanPotential_compact_preimages

end CannasHarness.Chapter17ActualEuclideanPotential

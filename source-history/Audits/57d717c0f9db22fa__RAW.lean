import CannasHarness.Chapter26ActualHW20ProjectiveTorusMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ContDiff Manifold
open scoped CannasHarness.Smooth.Ch25HW19Weights
namespace CannasActualHW20ProjectiveTorusRaw
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Smooth.Ch26HW20Hopf
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "T" => (N → Circle)

theorem original_torus_chart_literal (i : N) (g : T) (a : N → ℝ) (w u : A) :
    (∀ j : Fin n, (bookProjectiveTorusAction i).action g w j =
      ((g (i.succAbove j) : ℂ) / (g i : ℂ)) * w j) ∧
    fderiv ℝ (fun p : A => ∑ j : N,
      (-(1/2 : ℝ) * Complex.normSq (bookChartRep i p j) / ‖bookChartRep i p‖^2) * a j) w u =
      (bookAffineFSKernel w
        (WithLp.toLp 2 (fun j => ((a (i.succAbove j) - a i : ℝ) : ℂ) * Complex.I * w j)) u).im := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [bookProjectiveTorusAction_apply,bookProjectivePhase_apply,Circle.coe_div]
  · have h := homework20_3_torus_affine_hamiltonian_equation i (actualNativeRadianTangent a) w u
    rw [bookProjectiveTorus_fundamental_radian] at h
    simp only [bookProjectiveTorusMoment_apply,actualBookRadianCoords_radianTangent,
      bookProjectiveTorusAngleJet,bookProjectiveTorusMomentEntry,bookSquareNorm] at h
    exact h

theorem original_torus_center_and_effective (i : N) (g : T) (w : A) (c : ℝ) :
    ((∀ p : A, (bookProjectiveTorusAction i).action g p = p) ↔ ∀ j : N, g j = g i) ∧
    (∑ j : N, bookProjectiveTorusMomentEntry (bookChartRep i w) j) = -(1/2 : ℝ) ∧
    bookProjectiveTorusMoment i w (actualNativeRadianTangent (fun _ => c)) = -(1/2 : ℝ) * c ∧
    bookProjectiveTorusNormalizedMoment i w (actualNativeRadianTangent (fun _ => c)) = 0 ∧
    Module.finrank ℝ (bookProjectiveTorusMomentSum n).ker = n := by
  exact ⟨(bookProjectiveTorusAction_fixes_everywhere_iff i g).trans (bookProjectivePhase_mem_ker i g),
    bookProjectiveTorusMomentEntry_sum _
      (pivot_ne_zero_ambient i _ (bookChartRep_pivot_ne i w)),
    bookProjectiveTorusMoment_center i w c,
    bookProjectiveTorusNormalizedMoment_center_zero i w c,
    bookProjectiveTorusMomentCenterAnnihilator_finrank n⟩

theorem original_torus_period_and_effective_shift (i : N) (a : N → ℝ) (w u : A) :
    (bookProjectiveTorusAction i).fundamental (actualStockPeriodExponentialJet a) w =
      WithLp.toLp 2 (fun j : Fin n =>
        ((2 * Real.pi * (a (i.succAbove j) - a i) : ℝ) : ℂ) * Complex.I * w j) ∧
    fderiv ℝ (fun p => bookProjectiveTorusNormalizedMoment i p (actualNativeRadianTangent a)) w u =
      (bookAffineFSKernel w
        (WithLp.toLp 2 (fun k => ((a (i.succAbove k) - a i : ℝ) : ℂ) * Complex.I * w k)) u).im := by
  constructor
  · rw [bookProjectiveTorus_fundamental_periodOne]
    apply PiLp.ext
    intro j
    change (((2 * Real.pi * a (i.succAbove j) - 2 * Real.pi * a i : ℝ) : ℂ) *
      Complex.I * w j) =
        ((2 * Real.pi * (a (i.succAbove j)-a i) : ℝ) : ℂ) * Complex.I * w j
    rw [mul_sub]
  · have h := homework20_3_effective_torus_affine_hamiltonian_equation i (actualNativeRadianTangent a) w u
    rw [bookProjectiveTorus_fundamental_radian] at h
    exact h

theorem original_torus_actual_affine_tensor (i : N) (g : T) (w u v : A) :
    bookAffineFSKernel ((bookProjectiveTorusAction i).action g w)
      (fderiv ℝ ((bookProjectiveTorusAction i).action g) w u)
      (fderiv ℝ ((bookProjectiveTorusAction i).action g) w v) = bookAffineFSKernel w u v :=
  bookProjectiveTorus_preserves_affine_FS i g w u v

#print axioms original_torus_chart_literal
#print axioms original_torus_center_and_effective
#print axioms original_torus_period_and_effective_shift
#print axioms original_torus_actual_affine_tensor
end CannasActualHW20ProjectiveTorusRaw

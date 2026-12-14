import CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

def bookAuthorDiagonalPeriodFactor (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ)*bookAuthorPeriodRate)

theorem bookAuthorDiagonalPeriodFactor_zero : bookAuthorDiagonalPeriodFactor 0 = 1 := by
  simp [bookAuthorDiagonalPeriodFactor]

theorem bookAuthorDiagonalPeriodFactor_one : bookAuthorDiagonalPeriodFactor 1 = 1 := by
  simp [bookAuthorDiagonalPeriodFactor,bookAuthorPeriodRate,Complex.ofReal_mul]

theorem bookAuthorDiagonalPeriodFactor_norm (t : ℝ) :
    ‖bookAuthorDiagonalPeriodFactor t‖ = 1 := by
  have he : (t : ℂ)*bookAuthorPeriodRate = ((2*Real.pi*t : ℝ) : ℂ)*Complex.I := by
    unfold bookAuthorPeriodRate
    push_cast
    ring
  rw [bookAuthorDiagonalPeriodFactor,he]
  exact Complex.norm_exp_ofReal_mul_I _

theorem bookAuthorDiagonalPeriodFactor_normSq (t : ℝ) :
    Complex.normSq (bookAuthorDiagonalPeriodFactor t) = 1 := by
  rw [Complex.normSq_eq_norm_sq,bookAuthorDiagonalPeriodFactor_norm]
  norm_num

/-- The actual original diagonal phase orbit, not just a formal
vertical vector assigned to the kernel. -/
def bookAuthorDiagonalPeriodOrbit (w : BookAuthorIntervalLevel) (t : ℝ) :
    BookAuthorIntervalLevel :=
  ⟨bookAuthorDiagonalPeriodFactor t • w.val,(bookAuthorLevel_iff_energy _).mpr (by
    change Real.pi * (Complex.normSq (bookAuthorDiagonalPeriodFactor t * w.val 0)
      + Complex.normSq (bookAuthorDiagonalPeriodFactor t * w.val 1)) = 2
    rw [Complex.normSq_mul,Complex.normSq_mul,bookAuthorDiagonalPeriodFactor_normSq,one_mul,one_mul]
    exact bookAuthorLevel_energy w)⟩

theorem bookAuthorDiagonalPeriodOrbit_at_zero_one (w : BookAuthorIntervalLevel) :
    bookAuthorDiagonalPeriodOrbit w 0 = w ∧ bookAuthorDiagonalPeriodOrbit w 1 = w := by
  constructor <;> apply Subtype.ext
  · change bookAuthorDiagonalPeriodFactor 0 • w.val = w.val
    rw [bookAuthorDiagonalPeriodFactor_zero,one_smul]
  · change bookAuthorDiagonalPeriodFactor 1 • w.val = w.val
    rw [bookAuthorDiagonalPeriodFactor_one,one_smul]

theorem bookAuthorDiagonalPeriodOrbit_actual_fibre (w : BookAuthorIntervalLevel) (t : ℝ) :
    bookAuthorOrbitProjection (bookAuthorDiagonalPeriodOrbit w t) = bookAuthorOrbitProjection w := by
  apply bookAuthorDiagonalSphereHomeomorph.injective
  rw [← bookAuthorSphereAmbientProjection_on_original (bookAuthorDiagonalPeriodOrbit w t),
    ← bookAuthorSphereAmbientProjection_on_original w]
  have hφ : bookAuthorDiagonalPeriodFactor t ≠ 0 := Complex.exp_ne_zero _
  exact bookAuthorSphereAmbientProjection_complex_scale w.val (bookOriginalLevel_nonzero w) _ hφ

/-- The actual Fréchet time jet at zero of the original diagonal orbit,
with the literal period-one 2πi velocity. -/
theorem bookAuthorDiagonalPeriodOrbit_hasFDerivAt (w : BookAuthorIntervalLevel) :
    HasFDerivAt (fun t : ℝ => (bookAuthorDiagonalPeriodOrbit w t).val)
      (ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorPeriodVertical w.val)) 0 := by
  let J : ℝ →L[ℝ] ℂ := bookAuthorPeriodRate • Complex.ofRealCLM
  have hlin : HasFDerivAt (fun t : ℝ => (t : ℂ)*bookAuthorPeriodRate) J 0 :=
    (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).mul_const bookAuthorPeriodRate
  have h0 : HasFDerivAt bookAuthorDiagonalPeriodFactor (bookAuthorDiagonalPeriodFactor 0 • J) 0 :=
    hlin.cexp
  have hφ : HasFDerivAt bookAuthorDiagonalPeriodFactor J 0 := by
    rwa [bookAuthorDiagonalPeriodFactor_zero,one_smul] at h0
  let R : ℂ →L[ℝ] C2 := (ContinuousLinearMap.toSpanSingleton ℂ w.val).restrictScalars ℝ
  have hh : HasFDerivAt (R ∘ bookAuthorDiagonalPeriodFactor) (R.comp J) 0 :=
    R.hasFDerivAt.comp 0 hφ
  have he : R.comp J = ContinuousLinearMap.toSpanSingleton ℝ (bookAuthorPeriodVertical w.val) := by
    apply ContinuousLinearMap.ext
    intro s
    funext j
    change (bookAuthorPeriodRate*(s : ℂ))*w.val j =
      (s : ℂ)*(bookAuthorPeriodRate*w.val j)
    ring
  rwa [he] at hh

theorem bookAuthorActualPeriodVelocity_in_projection_kernel (w : BookAuthorIntervalLevel) :
    bookAuthorSphereRestrictedJet w ⟨bookAuthorPeriodVertical w.val,bookAuthorPeriodVertical_in_real_kernel w⟩ = 0 := by
  apply (bookAuthorSphereRestrictedJet_kernel_iff_period_vertical w _).mpr
  exact ⟨1,(one_smul ℝ (bookAuthorPeriodVertical w.val)).symm⟩

#print axioms bookAuthorDiagonalPeriodFactor_one
#print axioms bookAuthorDiagonalPeriodFactor_norm
#print axioms bookAuthorDiagonalPeriodOrbit
#print axioms bookAuthorDiagonalPeriodOrbit_at_zero_one
#print axioms bookAuthorDiagonalPeriodOrbit_actual_fibre
#print axioms bookAuthorDiagonalPeriodOrbit_hasFDerivAt
#print axioms bookAuthorActualPeriodVelocity_in_projection_kernel
end CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock


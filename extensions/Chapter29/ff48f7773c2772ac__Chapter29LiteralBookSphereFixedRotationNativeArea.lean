import CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1500000
noncomputable section

open Function Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereFixedRotationNativeArea
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativeRotationJet
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereFixedRotationSpatialJet

local notation "IS" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

theorem bookSpherePoleCharacter_normSq (b : Bool) (t : ℝ) :
    Complex.normSq (bookSpherePoleCharacter b t) = 1 := by
  cases b
  · exact bookPhase_normSq (bookSpherePeriodPhase t)
  · rw [bookSphereSouthCharacter_conj, Complex.normSq_conj]
    exact bookPhase_normSq (bookSpherePeriodPhase t)

/-- Both the density and the original signed plane area are invariant
under the actual chart character, including its south-chart inverse. -/
theorem bookSpherePoleRotation_local_area (b : Bool) (t : ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    bookSphereLocalAlternating (bookSpherePoleRotationLinear b t z)
      (bookSpherePoleRotationLinear b t ∘ v) = bookSphereLocalAlternating z v := by
  simp only [bookSphereLocalAlternating_apply, Function.comp_apply, bookSpherePoleRotationLinear_eval]
  rw [bookAuthorPlaneArea_scale, bookSpherePoleCharacter_normSq, one_mul]
  simp [bookAuthorSphereSignedCoefficient, bookRoundSphereDenominator, Complex.normSq_mul,
    bookSpherePoleCharacter_normSq]

def bookSphereRealRotationPullbackTwoForm (t : ℝ) (σ : BookSphereNativeTwoForm) :
    BookSphereNativeTwoForm :=
  fun p => (σ (bookSphereRealRotation t p)).compContinuousLinearMap
    (mfderiv IS IS (bookSphereRealRotation t) p)

/-- The established original outward form Ω = σ_out/(2π), not a
replacement standard form, is preserved at every native sphere point. -/
theorem bookSphereRealRotation_preserves_author_area (t : ℝ) :
    bookSphereRealRotationPullbackTwoForm t bookSphereNativeAuthorArea = bookSphereNativeAuthorArea := by
  funext p
  ext v
  change bookSphereNativeAuthorArea (bookSphereRealRotation t p)
    (mfderiv IS IS (bookSphereRealRotation t) p ∘ v) = bookSphereNativeAuthorArea p v
  unfold bookSphereNativeAuthorArea
  rw [bookSphereRealRotation_fixed_mfderiv]
  simp only [bookSphereActualChartAt, bookSphereRealRotation_chartKind, bookSphereRealRotation_in_chart]
  exact bookSpherePoleRotation_local_area (bookSphereChartKind p) t _ v

theorem bookSphereRealRotation_author_area_eval (t : ℝ) (p : BookRoundSphere)
    (u v : TangentSpace IS p) :
    bookSphereNativeAuthorArea (bookSphereRealRotation t p)
      ![mfderiv IS IS (bookSphereRealRotation t) p u, mfderiv IS IS (bookSphereRealRotation t) p v] =
      bookSphereNativeAuthorArea p ![u,v] := by
  have h := congrFun (bookSphereRealRotation_preserves_author_area t) p
  have hv := congrArg (fun σ : (TangentSpace IS p) [⋀^Fin 2]→L[ℝ] ℝ => σ ![u,v]) h
  change bookSphereNativeAuthorArea (bookSphereRealRotation t p)
    (mfderiv IS IS (bookSphereRealRotation t) p ∘ ![u,v]) = bookSphereNativeAuthorArea p ![u,v] at hv
  rwa [show mfderiv IS IS (bookSphereRealRotation t) p ∘ ![u,v] =
    ![mfderiv IS IS (bookSphereRealRotation t) p u, mfderiv IS IS (bookSphereRealRotation t) p v]
    from by ext j; fin_cases j <;> rfl] at hv

#print axioms bookSpherePoleCharacter_normSq
#print axioms bookSpherePoleRotation_local_area
#print axioms bookSphereRealRotation_preserves_author_area
#print axioms bookSphereRealRotation_author_area_eval
end CannasHarness.Chapter29LiteralBookSphereFixedRotationNativeArea

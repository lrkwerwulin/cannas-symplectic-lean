import CannasHarness.Chapter29LiteralBookAuthorNativeOrbitPhaseDerivative

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2350000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativePrincipalTransverseSlice
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorLevelNativePhaseParameters
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorIntrinsicDiagonalGenerator
open CannasHarness.Chapter29LiteralBookAuthorNativeOrbitPhaseDerivative

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold IC ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : IsManifold IC 1 BookRoundSphere := IsManifold.of_le (m := 1) (n := ∞) (by simp)
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- The actual native smooth slice with fixed pivot phase,
parametrized by the original stereographic complex coordinate. -/
def bookAuthorPrincipalSlice (b : Bool) (u : BookUnitPhase) (z : ℂ) : BookAuthorIntervalLevel :=
  bookLevelPhaseRatioParameter b (u,z)

theorem bookAuthorPrincipalSlice_contMDiff (b : Bool) (u : BookUnitPhase) :
    ContMDiff IC IZ ∞ (bookAuthorPrincipalSlice b u) :=
  (bookAuthorPhaseRatioParameter_native_contMDiff b).comp (contMDiff_const.prodMk contMDiff_id)

theorem bookAuthorPrincipalSlice_projection (b : Bool) (u : BookUnitPhase) (z : ℂ) :
    bookAuthorNativeProjection (bookAuthorPrincipalSlice b u z) = (bookSphereTwoCharts b).symm z :=
  bookAuthorNativeProjection_phaseRatioParameter b (u,z)

theorem bookAuthorPrincipalSlice_through (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    bookAuthorPrincipalSlice b (bookUnitize (w.val (bookLevelBase b)))
      (bookSphereTwoCharts b (bookAuthorNativeProjection w)) = w := by
  unfold bookAuthorPrincipalSlice
  rw [bookAuthorNativeProjection_chartRatio b w hw]
  exact bookLevelPhaseRatioParameter_readout b w hw

/-- Derivative of this exact slice, converted from the genuine
stereographic parameter tangent to the original sphere tangent. -/
def bookAuthorPrincipalHorizontalLift (b : Bool) (u : BookUnitPhase) (p : BookRoundSphere) :
    TangentSpace IC p →L[ℝ] TangentSpace IZ (bookAuthorPrincipalSlice b u (bookSphereTwoCharts b p)) :=
  (mfderiv IC IZ (bookAuthorPrincipalSlice b u) (bookSphereTwoCharts b p)).comp
    (mfderiv IC IC (bookSphereTwoCharts b) p)

theorem bookAuthorPrincipalHorizontalLift_right_inverse (b : Bool) (u : BookUnitPhase) (p : BookRoundSphere)
    (hp : p ∈ (bookSphereTwoCharts b).source) :
    (mfderiv IZ IC bookAuthorNativeProjection (bookAuthorPrincipalSlice b u (bookSphereTwoCharts b p))).comp
      (bookAuthorPrincipalHorizontalLift b u p) = ContinuousLinearMap.id ℝ (TangentSpace IC p) := by
  let e := bookSphereTwoCharts b
  let s := bookAuthorPrincipalSlice b u
  have hm := ((bookAuthorPrincipalSlice_contMDiff b u).mdifferentiable (by simp)) (e p)
  have hpj := (bookAuthorNativeProjection_contMDiff.mdifferentiable (by simp)) (s (e p))
  have h := mfderiv_comp (e p) hpj hm
  have hEq : bookAuthorNativeProjection ∘ s = e.symm := funext (bookAuthorPrincipalSlice_projection b u)
  rw [hEq] at h
  have he : e.MDifferentiable IC IC := mdifferentiable_of_mem_atlas (bookSphereTwoCharts_mem_atlas b)
  change (mfderiv IZ IC bookAuthorNativeProjection (s (e p))).comp
    ((mfderiv IC IZ s (e p)).comp (mfderiv IC IC e p)) = _
  rw [← ContinuousLinearMap.comp_assoc,← h]
  exact he.symm_comp_deriv hp

def bookAuthorNativePrincipalLiftAt (b : Bool) (w : BookAuthorIntervalLevel) :
    TangentSpace IC (bookAuthorNativeProjection w) →L[ℝ] TangentSpace IZ w :=
  bookAuthorPrincipalHorizontalLift b (bookUnitize (w.val (bookLevelBase b))) (bookAuthorNativeProjection w)

theorem bookAuthorNativePrincipalLiftAt_right_inverse (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) :
    (mfderiv IZ IC bookAuthorNativeProjection w).comp (bookAuthorNativePrincipalLiftAt b w) =
      ContinuousLinearMap.id ℝ (TangentSpace IC (bookAuthorNativeProjection w)) := by
  have hp : bookAuthorNativeProjection w ∈ (bookSphereTwoCharts b).source :=
    (bookAuthorNativeProjection_in_chart_iff b w).mpr hw
  have h := bookAuthorPrincipalHorizontalLift_right_inverse b
    (bookUnitize (w.val (bookLevelBase b))) (bookAuthorNativeProjection w) hp
  rw [bookAuthorPrincipalSlice_through b w hw] at h
  exact h

theorem bookAuthorNativePrincipalLiftAt_injective (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) : Injective (bookAuthorNativePrincipalLiftAt b w) := by
  have hL : LeftInverse (mfderiv IZ IC bookAuthorNativeProjection w) (bookAuthorNativePrincipalLiftAt b w) := by
    intro v
    exact congrArg (fun f : TangentSpace IC (bookAuthorNativeProjection w) →L[ℝ]
      TangentSpace IC (bookAuthorNativeProjection w) => f v) (bookAuthorNativePrincipalLiftAt_right_inverse b w hw)
  exact hL.injective

/-- The actual slice jet is transverse to the actual circle orbit.
Every original tangent vector has a unique vertical coefficient in
the decomposition determined by the literal section through w. -/
theorem bookAuthorNativePrincipalLiftAt_splits (b : Bool) (w : BookAuthorIntervalLevel)
    (hw : w ∈ bookLevelWindow b) (v : TangentSpace IZ w) :
    ∃! t : ℝ, v = t • bookAuthorIntrinsicDiagonalGenerator w +
      bookAuthorNativePrincipalLiftAt b w (mfderiv IZ IC bookAuthorNativeProjection w v) := by
  let L := mfderiv IZ IC bookAuthorNativeProjection w
  let D := bookAuthorNativePrincipalLiftAt b w
  have h := congrArg (fun f : TangentSpace IC (bookAuthorNativeProjection w) →L[ℝ]
    TangentSpace IC (bookAuthorNativeProjection w) => f (L v)) (bookAuthorNativePrincipalLiftAt_right_inverse b w hw)
  change L (D (L v)) = L v at h
  have hz : L (v - D (L v)) = 0 := by
    rw [map_sub,h,sub_self]
  obtain ⟨t,ht⟩ := (bookAuthorNativeProjection_kernel_iff_intrinsic_action w (v - D (L v))).mp hz
  have he : v = t • bookAuthorIntrinsicDiagonalGenerator w + D (L v) := sub_eq_iff_eq_add.mp ht
  refine ⟨t,he,?_⟩
  intro a ha
  apply smul_left_injective ℝ (bookAuthorIntrinsicDiagonalGenerator_ne_zero w)
  exact add_right_cancel (ha.symm.trans he)

theorem bookAuthorNativePrincipalLift_exists_everywhere (w : BookAuthorIntervalLevel) :
    ∃ b : Bool, w ∈ bookLevelWindow b ∧
      (mfderiv IZ IC bookAuthorNativeProjection w).comp (bookAuthorNativePrincipalLiftAt b w) =
        ContinuousLinearMap.id ℝ (TangentSpace IC (bookAuthorNativeProjection w)) ∧
      ∀ v : TangentSpace IZ w, ∃! t : ℝ, v = t • bookAuthorIntrinsicDiagonalGenerator w +
        bookAuthorNativePrincipalLiftAt b w (mfderiv IZ IC bookAuthorNativeProjection w v) := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, w ∈ bookLevelWindow b := by
    rcases bookLevelWindow_cover w with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  exact ⟨b,hb,bookAuthorNativePrincipalLiftAt_right_inverse b w hb,bookAuthorNativePrincipalLiftAt_splits b w hb⟩

#print axioms bookAuthorPrincipalSlice_contMDiff
#print axioms bookAuthorPrincipalSlice_projection
#print axioms bookAuthorPrincipalSlice_through
#print axioms bookAuthorPrincipalHorizontalLift_right_inverse
#print axioms bookAuthorNativePrincipalLiftAt_right_inverse
#print axioms bookAuthorNativePrincipalLiftAt_injective
#print axioms bookAuthorNativePrincipalLiftAt_splits
#print axioms bookAuthorNativePrincipalLift_exists_everywhere
end CannasHarness.Chapter29LiteralBookAuthorNativePrincipalTransverseSlice

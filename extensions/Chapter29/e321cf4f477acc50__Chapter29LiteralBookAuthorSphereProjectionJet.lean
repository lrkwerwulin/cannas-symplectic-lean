import CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Filter Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookAuthorSphereRatios
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorSphereFullArea
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSphereOutwardArea
open CannasHarness.Chapter29LiteralBookRoundSphereAreaTransitions
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookAuthorSphereAmbientProjection

local notation "IW" => 𝓘(ℝ,C2)
local notation "I₂" => 𝓘(ℝ,ℂ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : IsManifold I₂ ∞ BookRoundSphere := bookRoundSphere_real_isManifold
local instance : IsManifold I₂ 1 BookRoundSphere :=
  IsManifold.of_le (m := 1) (n := ∞) (by simp)

def bookProjectionInverseChartJet (i : Bool) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  mfderiv I₂ I₂ (bookSphereTwoCharts i).symm z

theorem bookProjectionInverseChartJet_bijective (i : Bool) (z : ℂ) :
    Bijective (bookProjectionInverseChartJet i z) := by
  have he : (bookSphereTwoCharts i).MDifferentiable I₂ I₂ :=
    mdifferentiable_of_mem_atlas (bookSphereTwoCharts_mem_atlas i)
  have hz : z ∈ (bookSphereTwoCharts i).symm.source := by
    rw [OpenPartialHomeomorph.symm_source,bookSphereTwoCharts_target]
    exact mem_univ _
  exact he.symm.mfderiv_bijective hz

def bookProjectionRatioJet (i : Bool) (w : C2) : C2 →L[ℝ] ℂ :=
  bookAuthorRatioJet (bookProjectionDen i) (bookProjectionNum i) w

def bookProjectionAmbientJet (w : C2) : C2 →L[ℝ] ℂ :=
  mfderiv IW I₂ bookAuthorSphereAmbientProjection w

theorem bookProjectionRatio_hasFDerivAt (i : Bool) (w : C2) (hw : w ∈ bookProjectionWindow i) :
    HasFDerivAt (bookProjectionRatio i) (bookProjectionRatioJet i w) w :=
  bookAuthorRatio_hasFDerivAt (bookProjectionDen i) (bookProjectionNum i) w hw

/-- The genuine native derivative of the one ambient extension, not
an independent derivative assigned in each of its two charts. -/
theorem bookProjectionAmbientJet_in_window (i : Bool) (w : C2) (hw : w ∈ bookProjectionWindow i) :
    bookProjectionAmbientJet w =
      (bookProjectionInverseChartJet i (bookProjectionRatio i w)).comp (bookProjectionRatioJet i w) := by
  have hr : HasMFDerivAt IW I₂ (bookProjectionRatio i) w (bookProjectionRatioJet i w) :=
    (bookProjectionRatio_hasFDerivAt i w hw).hasMFDerivAt
  have he : MDifferentiableAt I₂ I₂ (bookSphereTwoCharts i).symm (bookProjectionRatio i w) :=
    bookSphereInverseChart_mdifferentiableAt i (bookProjectionRatio i w)
  have hh := he.hasMFDerivAt.comp w hr
  have hs : bookAuthorSphereAmbientProjection =ᶠ[𝓝 w]
      ((bookSphereTwoCharts i).symm ∘ bookProjectionRatio i) := by
    filter_upwards [(bookProjectionWindow_open i).mem_nhds hw] with y hy
    exact bookAuthorSphereAmbientProjection_in_window i y hy
  exact (hh.congr_of_eventuallyEq hs).mfderiv

/-- The original zero level's REAL tangent-kernel carries the ambient
differential into the genuine native sphere tangent over H[ w ]. -/
def bookAuthorSphereRestrictedJet (w : BookAuthorIntervalLevel) :
    BookAuthorDiagonalKernel w.val →L[ℝ]
      TangentSpace I₂ (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)) :=
  (bookProjectionAmbientJet w.val).comp (BookAuthorDiagonalKernel w.val).subtypeL

theorem bookAuthorSphereRestrictedJet_eval (w : BookAuthorIntervalLevel) (v : BookAuthorDiagonalKernel w.val) :
    (bookAuthorSphereRestrictedJet w v : ℂ) = bookProjectionAmbientJet w.val v.val := rfl

private theorem actual_chart_pairing (i : Bool) (z u v : ℂ) :
    bookSphereNativeAuthorArea ((bookSphereTwoCharts i).symm z)
      ![bookProjectionInverseChartJet i z u,bookProjectionInverseChartJet i z v] =
    bookAuthorSphereSignedCoefficient z * bookAuthorPlaneArea u v := by
  have h := congrArg (fun A : ℂ [⋀^Fin 2]→L[ℝ] ℝ => A ![u,v])
    (bookSphereNativeAuthorArea_actual_chart i z)
  exact h

private theorem bookAuthorKernel_ratioArea (i : Bool) (w : BookAuthorIntervalLevel)
    (hw : w.val ∈ bookProjectionWindow i) (u v : BookAuthorDiagonalKernel w.val) :
    bookAuthorAmbientArea u.val v.val =
      bookAuthorSphereSignedCoefficient (bookProjectionRatio i w.val) *
        bookAuthorPlaneArea (bookProjectionRatioJet i w.val u.val) (bookProjectionRatioJet i w.val v.val) := by
  have hJ := (bookProjectionRatio_hasFDerivAt i w.val hw).fderiv
  cases i
  · have h := bookAuthorNorth_full_kernel_pullback w hw u.val v.val u.property v.property
    rw [bookAuthorSphereNorthChart_ratio w hw] at h
    change fderiv ℝ (bookAuthorRatio 0 1) w.val = bookProjectionRatioJet false w.val at hJ
    rwa [hJ] at h
  · have h := bookAuthorSouth_full_kernel_pullback w hw u.val v.val u.property v.property
    rw [bookAuthorSphereSouthChart_ratio w hw] at h
    change fderiv ℝ (bookAuthorRatio 1 0) w.val = bookProjectionRatioJet true w.val at hJ
    rwa [hJ] at h

/-- The full two-form pulls back correctly on EVERY pair in the
literal ambient dν kernel at every original w, for the one actual
sphere quotient, not merely on two section images. -/
theorem bookAuthorSphereRestrictedJet_pullback (w : BookAuthorIntervalLevel)
    (u v : BookAuthorDiagonalKernel w.val) :
    bookSphereNativeAuthorArea (bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w))
      ![bookAuthorSphereRestrictedJet w u,bookAuthorSphereRestrictedJet w v] =
      bookAuthorAmbientArea u.val v.val := by
  obtain ⟨i,hi⟩ : ∃ i : Bool, w.val ∈ bookProjectionWindow i := by
    rcases bookProjectionWindow_cover w.val (bookOriginalLevel_nonzero w) with hn|hs
    · exact ⟨false,hn⟩
    · exact ⟨true,hs⟩
  let z := bookProjectionRatio i w.val
  let p0 := bookAuthorDiagonalSphereHomeomorph (bookAuthorOrbitProjection w)
  let p1 := (bookSphereTwoCharts i).symm z
  let R := bookProjectionRatioJet i w.val
  let D := bookProjectionInverseChartJet i z
  let A := fun (p : BookRoundSphere) (a b : ℂ) => bookSphereNativeAuthorArea p ![a,b]
  have hP : p0 = p1 := (bookAuthorSphereAmbientProjection_on_original w).symm.trans
    (bookAuthorSphereAmbientProjection_in_window i w.val hi)
  have hJ := bookProjectionAmbientJet_in_window i w.val hi
  have hu : (bookAuthorSphereRestrictedJet w u : ℂ) = D (R u.val) :=
    congrArg (fun L : C2 →L[ℝ] ℂ => L u.val) hJ
  have hv : (bookAuthorSphereRestrictedJet w v : ℂ) = D (R v.val) :=
    congrArg (fun L : C2 →L[ℝ] ℂ => L v.val) hJ
  let a0 : ℂ := bookAuthorSphereRestrictedJet w u
  let b0 : ℂ := bookAuthorSphereRestrictedJet w v
  have hPair : (p0,a0,b0) = (p1,D (R u.val),D (R v.val)) :=
    Prod.ext hP (Prod.ext hu hv)
  have h0 := congrArg (fun q : BookRoundSphere × ℂ × ℂ => A q.1 q.2.1 q.2.2) hPair
  exact h0.trans ((actual_chart_pairing i z (R u.val) (R v.val)).trans
    (bookAuthorKernel_ratioArea i w hi u v).symm)

#print axioms bookProjectionInverseChartJet_bijective
#print axioms bookProjectionRatio_hasFDerivAt
#print axioms bookProjectionAmbientJet_in_window
#print axioms bookAuthorSphereRestrictedJet
#print axioms bookAuthorSphereRestrictedJet_eval
#print axioms bookAuthorSphereRestrictedJet_pullback
end CannasHarness.Chapter29LiteralBookAuthorSphereProjectionJet


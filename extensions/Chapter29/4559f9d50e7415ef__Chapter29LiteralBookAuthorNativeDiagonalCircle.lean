import CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookIntervalSphereComparison
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookSphereNativeHeightStrata
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeProjection
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionProduct
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductDiffeomorph
open CannasHarness.Chapter29LiteralBookAuthorSphereDiagonalClock
open CannasHarness.Chapter29LiteralBookAuthorSpherePhaseProductPeriod
open CannasHarness.Chapter29LiteralBookAuthorSphereProjectionRank

local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace
local instance : ChartedSpace ℝ BookUnitPhase := bookNativeUnitPhaseChartedSpace
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace

/-- Common complex multiplication on the two literal author coordinates,
in the same zero-level subtype at every point, including the two poles. -/
def bookAuthorNativeDiagonalAct (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    BookAuthorIntervalLevel :=
  ⟨u.val • w.val,(bookAuthorLevel_iff_energy _).mpr (by
    change Real.pi * (normSq (u.val * w.val 0) + normSq (u.val * w.val 1)) = 2
    rw [normSq_mul,normSq_mul,bookPhase_normSq,one_mul,one_mul]
    exact bookAuthorLevel_energy w)⟩

theorem bookAuthorNativeDiagonalAct_one (w : BookAuthorIntervalLevel) :
    bookAuthorNativeDiagonalAct (bookSpherePeriodPhase 0) w = w := by
  apply Subtype.ext
  change bookSpherePoleCharacter false 0 • w.val = w.val
  rw [bookSpherePoleCharacter_zero,one_smul]

theorem bookAuthorNativeDiagonalAct_mul (u v : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookAuthorNativeDiagonalAct (bookGeometricPhaseProduct u v) w =
      bookAuthorNativeDiagonalAct u (bookAuthorNativeDiagonalAct v w) := by
  apply Subtype.ext
  change (u.val*v.val) • w.val = u.val • (v.val • w.val)
  exact (smul_smul u.val v.val w.val).symm

theorem bookAuthorNativeDiagonalAct_period (t : ℝ) (w : BookAuthorIntervalLevel) :
    bookAuthorNativeDiagonalAct (bookSpherePeriodPhase t) w = bookAuthorDiagonalPeriodOrbit w t := by
  apply Subtype.ext
  change bookSpherePoleCharacter false t • w.val = bookAuthorDiagonalPeriodFactor t • w.val
  have he : bookSpherePoleCharacter false t = bookAuthorDiagonalPeriodFactor t := by
    simp [bookSpherePoleCharacter,bookSphereRateInPoleChart,bookSpherePeriodRate,bookAuthorDiagonalPeriodFactor,
      bookAuthorPeriodRate,Complex.ofReal_mul]
  rw [he]

theorem bookAuthorNativeDiagonalAct_injective_orbit (w : BookAuthorIntervalLevel) :
    Injective (fun u : BookUnitPhase => bookAuthorNativeDiagonalAct u w) := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, w ∈ bookLevelWindow b := by
    rcases bookLevelWindow_cover w with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  intro u v h
  have hh := congrArg (fun z : BookAuthorIntervalLevel => z.val (bookLevelBase b)) h
  change u.val * w.val (bookLevelBase b) = v.val * w.val (bookLevelBase b) at hh
  exact Subtype.ext (mul_right_cancel₀ hb hh)

theorem bookAuthorNativeDiagonalAct_over_sphere (u : BookUnitPhase) (w : BookAuthorIntervalLevel) :
    bookAuthorNativeProjection (bookAuthorNativeDiagonalAct u w) = bookAuthorNativeProjection w := by
  have h := (bookAuthorLevelSphere_equal_iff w (bookAuthorNativeDiagonalAct u w)).mpr ⟨u,fun _ => rfl⟩
  exact (bookAuthorDiagonalSphereHomeomorph_on_original _).trans (h.symm.trans
    (bookAuthorDiagonalSphereHomeomorph_on_original w).symm)

/-- Genuine free and transitive action on each actual sphere fiber.
No nonvanishing of both pivot coordinates is stipulated. -/
theorem bookAuthorNativeDiagonalAct_unique_fibre (w z : BookAuthorIntervalLevel) :
    bookAuthorNativeProjection w = bookAuthorNativeProjection z ↔
      ∃! u : BookUnitPhase, bookAuthorNativeDiagonalAct u w = z := by
  constructor
  · intro h
    have h' : bookAuthorLevelSphere w = bookAuthorLevelSphere z :=
      (bookAuthorDiagonalSphereHomeomorph_on_original w).symm.trans
        (h.trans (bookAuthorDiagonalSphereHomeomorph_on_original z))
    obtain ⟨u,hu⟩ := (bookAuthorLevelSphere_equal_iff w z).mp h'
    have hu' : bookAuthorNativeDiagonalAct u w = z := Subtype.ext (funext hu)
    exact ⟨u,hu',fun v hv => bookAuthorNativeDiagonalAct_injective_orbit w (hv.trans hu'.symm)⟩
  · rintro ⟨u,rfl,_⟩
    exact (bookAuthorNativeDiagonalAct_over_sphere u w).symm

theorem bookAuthorNativeSphereProduct_equivariant (b : Bool) (u : BookUnitPhase)
    (q : BookAuthorPhaseSphereProduct b) :
    (bookAuthorSpherePhaseProductDiffeomorph b (bookGeometricPhaseProduct u q.1,q.2)).val =
      bookAuthorNativeDiagonalAct u (bookAuthorSpherePhaseProductDiffeomorph b q).val :=
  Subtype.ext (bookAuthorSpherePhaseProductDiffeomorph_diagonal b u q)

#print axioms bookAuthorNativeDiagonalAct_one
#print axioms bookAuthorNativeDiagonalAct_mul
#print axioms bookAuthorNativeDiagonalAct_period
#print axioms bookAuthorNativeDiagonalAct_injective_orbit
#print axioms bookAuthorNativeDiagonalAct_over_sphere
#print axioms bookAuthorNativeDiagonalAct_unique_fibre
#print axioms bookAuthorNativeSphereProduct_equivariant
end CannasHarness.Chapter29LiteralBookAuthorNativeDiagonalCircle

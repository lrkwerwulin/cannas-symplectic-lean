import CannasHarness.Chapter30ActualAnchoredBandOverlapOpens

/-! The actual change of anchors identifies a true source-section
point with a point of the target saturation. Normalizing that
point by the target phase produces one gauge for every clock. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (P : BookActualMomentBandHomeo μ hInv c r)
  (a b : ↥(bookActualClockOpens (BookActualClockCoordinates ι) r))
local notation "C" => (bookActualClockOpens (BookActualClockCoordinates ι) r)
local notation "La" => (BookPhysicalMomentFibre μ hInv (c+a.val))
local notation "Lb" => (BookPhysicalMomentFibre μ hInv (c+b.val))
local notation "Qa" => (BookPhysicalMomentQuotient μ hInv (c+a.val))
local notation "Qb" => (BookPhysicalMomentQuotient μ hInv (c+b.val))
local notation "pa" => (bookBandOrbitClass G : La → Qa)
local notation "pb" => (bookBandOrbitClass G : Lb → Qb)
local notation "ra" => (bookActualAnchoredPhysicalBandReadoutHomeo P a)
local notation "rb" => (bookActualAnchoredPhysicalBandReadoutHomeo P b)
local notation "EP" => (bookActualPhaseAnchorPhysicalChange P a b)
local notation "DQ" => (bookActualPhaseAnchorOrbitChange P a b)

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+a.val))]
  [ChartedSpace F (BookPhysicalMomentFibre μ hInv (c+b.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+a.val))]
  [ChartedSpace H (BookPhysicalMomentQuotient μ hInv (c+b.val))]
variable {x : BookPhysicalMomentFibre μ hInv (c+a.val)}
  {y : BookPhysicalMomentFibre μ hInv (c+b.val)}
  (S : BookActualCenteredOrbitSection (E:=F) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=F) (H:=H) G y)
local notation "Ua" => (bookActualPhaseAnchorOverlapBase P a b S T)
local notation "Ub" => (bookActualPhaseAnchorOverlapBase P b a T S)
local notation "σ" => (bookActualPhaseAnchorOverlapBaseMap P a b S T)
local notation "qS" => (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P a b S T))
local notation "qT" => (Opens.inclusion (book_actual_phase_anchor_overlap_base_le P b a T S))

/-- Read the exact source section point in the actual target
level, and retain its real membership in the target saturation. -/
def bookActualPhaseAnchorGaugePoint (q : Ua) : T.saturation :=
  ⟨EP (S.lift (qS q)),by
    change pb (EP (S.lift (qS q))) ∈ T.base
    rw [← book_actual_phase_anchor_change_class P a b,S.projection]
    exact q.property.2⟩

theorem book_actual_phase_anchor_gauge_base (q : Ua) :
    T.baseReadout (bookActualPhaseAnchorGaugePoint P a b S T q) = qT (σ q) := by
  apply Subtype.ext
  change pb (EP (S.lift (qS q))) = DQ q.val
  rw [← book_actual_phase_anchor_change_class P a b,S.projection]

variable (hFree : ∀ (g : G) (v : BookPhysicalMomentFibre μ hInv (c+b.val)), g • v = v → g = 1)

/-- The actual anchor-to-anchor gauge: the target phase of
the original source section brought to the target at its anchor. -/
def bookActualPhaseAnchorOverlapGauge (q : Ua) : G :=
  T.phase hFree (bookActualPhaseAnchorGaugePoint P a b S T q)

local notation "τ" => (bookActualPhaseAnchorOverlapGauge P a b S T hFree)

theorem book_actual_phase_anchor_overlap_gauge_spec (q : Ua) :
    τ q • T.lift (qT (σ q)) = EP (S.lift (qS q)) := by
  let z := bookActualPhaseAnchorGaugePoint P a b S T q
  have h := T.phase_spec hFree z
  change T.phase hFree z • T.lift (T.baseReadout z) = EP (S.lift (qS q)) at h
  rw [book_actual_phase_anchor_gauge_base P a b S T q] at h
  exact h

/-- For every clock on the genuine common band, the two
actual local writes give the same original representative.
The right multiplication comes from the original left action. -/
theorem book_actual_phase_anchor_same_write (g : G) (q : Ua) (t : C) :
    (rb).symm ((g*τ q) • T.lift (qT (σ q)),t) =
      (ra).symm (g • S.lift (qS q),t) := by
  rw [mul_smul,book_actual_phase_anchor_overlap_gauge_spec P a b S T hFree,
    ← book_actual_phase_anchor_change_equivariant P a b g]
  exact book_actual_phase_anchor_write_same P a b _ t

end Cannas.ActualBookNearbyFree

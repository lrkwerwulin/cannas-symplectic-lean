import CannasHarness.Chapter30ActualNativeFixedSectionSaturationDiffeomorph

/-! Intersect the actual fixed-section base opens and use the
genuine compact-free phase to relate the two original sections.
The overlap remains in the original orbit quotient and level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

section OrbitOpens
variable (G : Type*) [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]

/-- The open physical saturation of an actual quotient open. -/
def bookNativeOrbitPreimage (U : Opens (BookBandOrbitQuotient G X)) : Opens X :=
  ⟨bookBandOrbitClass G ⁻¹' U,U.isOpen.preimage (book_band_orbit_class_continuous G)⟩

theorem book_native_orbit_preimage_mono
    {U V : Opens (BookBandOrbitQuotient G X)} (h : U ≤ V) :
    bookNativeOrbitPreimage G U ≤ bookNativeOrbitPreimage G V := fun _ hz => h hz
end OrbitOpens

namespace BookActualCenteredOrbitSection
variable {G E H X : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace X] [ChartedSpace E X] [MulAction G X]
  [ChartedSpace H (BookBandOrbitQuotient G X)]
local notation "Q" => (BookBandOrbitQuotient G X)
local notation "p" => (bookBandOrbitClass G : X → Q)
variable {x y : X} (S : BookActualCenteredOrbitSection (E:=E) (H:=H) G x)
  (T : BookActualCenteredOrbitSection (E:=E) (H:=H) G y)

/-- The true common open in the single native orbit quotient. -/
def overlapBase : Opens Q := S.base ⊓ T.base

/-- Pullback of the common base equals the actual intersection
of the two original full physical saturations. -/
theorem overlap_preimage_eq :
    bookNativeOrbitPreimage G (S.overlapBase T) = S.saturation ⊓ T.saturation := by
  apply Opens.ext
  ext z
  rfl

theorem overlap_preimage_mem (z : X) :
    z ∈ bookNativeOrbitPreimage G (S.overlapBase T) ↔
      z ∈ S.saturation ∧ z ∈ T.saturation := Iff.rfl

theorem orbit_preimage_le_saturation {U : Opens Q} (hU : U ≤ S.base) :
    bookNativeOrbitPreimage G U ≤ S.saturation :=
  book_native_orbit_preimage_mono G hU

/-- Original section product map on the restriction to a base
open, retaining the exact original quotient class. -/
def restrictedPhaseMap {U : Opens Q} (hU : U ≤ S.base) (a : G × U) :
    bookNativeOrbitPreimage G U :=
  ⟨a.1 • S.lift (Opens.inclusion hU a.2),by
    change p (a.1 • S.lift (Opens.inclusion hU a.2)) ∈ U
    rw [book_actual_fixed_orbit_class_smul,S.projection]
    exact a.2.property⟩

theorem restricted_phase_class {U : Opens Q} (hU : U ≤ S.base) (a : G × U) :
    p (S.restrictedPhaseMap hU a).val = a.2.val :=
  (book_actual_fixed_orbit_class_smul G a.1 (S.lift (Opens.inclusion hU a.2))).trans
    (S.projection (Opens.inclusion hU a.2))

/-- The genuine first section point, now placed in the literal
second saturation using its original class. -/
def overlapSectionPoint (q : S.overlapBase T) : T.saturation :=
  ⟨S.lift (Opens.inclusion inf_le_left q),by
    change p (S.lift (Opens.inclusion inf_le_left q)) ∈ T.base
    rw [S.projection]
    exact q.property.2⟩

variable (hFree : ∀ (g : G) (z : X), g • z = z → g = 1)

/-- Transition label read out by the original inverse phase of
the second whole patch at the first original section. -/
def overlapGauge (q : S.overlapBase T) : G :=
  T.phase hFree (S.overlapSectionPoint T q)

theorem overlap_gauge_spec (q : S.overlapBase T) :
    S.overlapGauge T hFree q • T.lift (Opens.inclusion inf_le_right q) =
      S.lift (Opens.inclusion inf_le_left q) := by
  let z := S.overlapSectionPoint T q
  have hq : T.baseReadout z = Opens.inclusion inf_le_right q :=
    Subtype.ext (S.projection (Opens.inclusion inf_le_left q))
  have h := T.phase_spec hFree z
  rw [hq] at h
  exact h

theorem overlap_phase_right_product (a : G × S.overlapBase T) :
    T.phase hFree
      (Opens.inclusion (T.orbit_preimage_le_saturation inf_le_right)
        (S.restrictedPhaseMap inf_le_left a)) = a.1 * S.overlapGauge T hFree a.2 := by
  let z := Opens.inclusion (T.orbit_preimage_le_saturation inf_le_right)
    (S.restrictedPhaseMap inf_le_left a)
  have hq : T.baseReadout z = Opens.inclusion inf_le_right a.2 :=
    Subtype.ext (S.restricted_phase_class inf_le_left a)
  apply (T.phase_unique hFree z _ ?_).symm
  rw [hq,mul_smul,S.overlap_gauge_spec T hFree a.2]
  rfl

end BookActualCenteredOrbitSection
end Cannas.ActualBookNearbyFree

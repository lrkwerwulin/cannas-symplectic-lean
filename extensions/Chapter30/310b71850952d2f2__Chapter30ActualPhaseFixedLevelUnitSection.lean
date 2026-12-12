import CannasHarness.Chapter30ActualNativeSliceLevelAtlas
import CannasHarness.Chapter30ActualAdaptedPhaseTangentSplit
import CannasHarness.Chapter30ActualPhaseLevelOrbitQuotient

/-! The literal unit representative of the existing true orbit
quotient, viewed as an ambient map, is smooth on the constructed
smooth slice level. No smooth structure on the upstairs level or
orbit quotient is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualSliceReducedForm
open Ch30ActualCoverLiouville Ch30ActualFreePhaseReduction Ch30ActualSliceLevelAtlas

def actualFixedLevelUnit {G X Y : Type*} [One G]
    (m : X→Y) (c : Y) (x : ActualNativeFixedLevel m c) : G×X :=
  (1,x.val)

theorem actual_fixed_level_unit_is_quotient_representative {G X Y : Type*} [Group G]
    (f : G×X→Y) (m : X→Y) (hFact : f=m∘(Prod.snd : G×X→X))
    (c : Y) (x : ActualNativeFixedLevel m c) :
    (actualPhaseSliceLevelSection f m hFact c x).val=actualFixedLevelUnit (G:=G) m c x :=
  rfl

variable {G D B K X E N Y : Type*} [One G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace X] [ChartedSpace B X]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IB" => 𝓘(ℝ,B)
local notation "IK" => 𝓘(ℝ,K)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,D) IB
local notation "IE" => 𝓘(ℝ,E)

theorem actual_fixed_level_unit_smooth
    (m : X→Y) (c : Y) [ChartedSpace K (ActualNativeFixedLevel m c)]
    (hi : ContMDiff IK IB ∞ (Subtype.val : ActualNativeFixedLevel m c→X))
    (q : G×X→N) (hq : IsLocalDiffeomorph IP IE ∞ q) :
    letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
    ContMDiff IK IE ∞ (actualFixedLevelUnit (G:=G) m c) := by
  letI := actualCoverAdaptedChartedSpace (E:=E) IP q hq
  have h : ContMDiff IB IP ∞ (fun x : X=>((1:G),x)) :=
    contMDiff_const.prodMk contMDiff_id
  exact (actual_cover_adapted_identity_smooth_both IP q hq).1.comp (h.comp hi)

#print axioms actual_fixed_level_unit_is_quotient_representative
#print axioms actual_fixed_level_unit_smooth
end CannasHarness.Smooth.Ch30ActualSliceReducedForm

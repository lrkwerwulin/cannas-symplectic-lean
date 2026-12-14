import CannasHarness.Chapter30ActualRadianClockInfinitesimalFreeness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 140000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Topology TopologicalSpace
open scoped ContDiff Manifold

namespace ActualRankTwoRadianNativeInfinitesimalFreenessAudit

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction (BookRadianTorus (Fin 2)) M]
local notation "Y" => (Fin 2 → ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IAct" => (ModelWithCorners.prod 𝓘(ℝ,Fin 2→ℝ) IE)

private def a : Y := ![(1:ℝ),-2]
private def b : Y := ![(0:ℝ),-2]

/-- The actual mixed marked line, at a NEGATIVE nonzero time:
a vanishing true origin direction translates to this true zero jet. -/
theorem audit_rank_two_mixed_zero_jet_at_negative_time
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=Fin 2) (M:=M)))
    (x : M) (hzero : bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x a = 0) :
    HasMFDerivAt IR IE (bookRadianMarkedOrbitLine (ι:=Fin 2) x a) ((-3:ℝ)/2) 0 :=
  book_radian_marked_orbit_line_zero_jet_all (ι:=Fin 2) (E:=E) hAct x a hzero _

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- Two actual signed rank-two directions with the same second
coordinate have different native orbit jets at an original free point. -/
theorem audit_native_rank_two_free_distinct_mixed_directions
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=Fin 2) (M:=M)))
    (x : M) (hFree : ∀ g : BookRadianTorus (Fin 2), g • x = x → g = 1) :
    bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x a ≠
      bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x b := by
  intro h
  have hab : a = b := book_actual_radian_free_point_orbit_jet_injective (ι:=Fin 2) (E:=E) hAct x hFree h
  have hbad : (1:ℝ) = 0 := by simpa [a,b] using congrFun hab (0:Fin 2)
  exact one_ne_zero hbad

end ActualRankTwoRadianNativeInfinitesimalFreenessAudit

#print axioms book_radian_marked_orbit_line_zero_jet_all
#print axioms book_native_zero_real_curve_jet_locally_constant
#print axioms book_native_zero_real_curve_jet_const
#print axioms book_actual_radian_free_point_orbit_jet_injective
#print axioms ActualRankTwoRadianNativeInfinitesimalFreenessAudit.audit_rank_two_mixed_zero_jet_at_negative_time
#print axioms ActualRankTwoRadianNativeInfinitesimalFreenessAudit.audit_native_rank_two_free_distinct_mixed_directions

end Cannas.ActualBookNearbyFree

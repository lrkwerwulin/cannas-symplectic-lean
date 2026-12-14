import CannasHarness.Chapter30ActualRadianMarkedClockJet
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 130000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (Radian circlePhase circlePhase_cast)

namespace ActualRankTwoRadianMarkedNativeClockAudit

local notation "Y" => (Fin 2 → ℝ)
local notation "G" => (BookRadianTorus (Fin 2))
local notation "IY" => 𝓘(ℝ,Fin 2→ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
private def a : Y := ![(1:ℝ),-2]

/-- The literal positive half-turn in the FIRST original phase. -/
theorem audit_radian_marked_native_rank_two_half_turn :
    bookRadianComplexCharacter (bookRadianMarkedPhase ((1/2:ℝ) • a) (0:Fin 2)) = -1 := by
  rw [actual_book_radian_complexCharacter_value]
  change circlePhase ((2*Real.pi*((1/2:ℝ)*1) : ℝ) : Radian) = -1
  have hh : 2*Real.pi*((1/2:ℝ)*1) = Real.pi := by ring
  rw [hh,circlePhase_cast,Complex.exp_pi_mul_I]

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IAct" => (ModelWithCorners.prod IY IE)

/-- In the true original rank-two marked action, the actual
signed mixed line's native derivative evaluates on positive time
one to the native marked orbit jet of exactly (1,-2). -/
theorem audit_radian_marked_native_rank_two_mixed_line_jet
    (hAct : ContMDiff IAct IE ∞ (bookRadianRealClockAction (ι:=Fin 2) (M:=M))) (x : M) :
    let γ := bookRadianMarkedOrbitLine (ι:=Fin 2) x a
    let J := bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x
    HasMFDerivAt IR IE γ 0 (J.comp (ContinuousLinearMap.toSpanSingleton ℝ a)) ∧
      (mfderiv IR IE γ (0:ℝ) : ℝ →L[ℝ] E) (1:ℝ) = J a := by
  let γ := bookRadianMarkedOrbitLine (ι:=Fin 2) x a
  let J := bookRadianMarkedAmbientOrbitJet (ι:=Fin 2) (E:=E) x
  have h := book_radian_marked_orbit_line_has_jet_zero (ι:=Fin 2) (E:=E) hAct x a
  refine ⟨h,?_⟩
  change (mfderiv IR IE γ (0:ℝ) : ℝ →L[ℝ] E) (1:ℝ) = J a
  rw [h.mfderiv]
  change J ((1:ℝ)•a) = J a
  rw [one_smul]

end ActualRankTwoRadianMarkedNativeClockAudit

#print axioms bookRadianMarkedPhase
#print axioms book_radian_marked_phase_zero
#print axioms book_radian_marked_phase_add
#print axioms book_radian_marked_phase_detect_line
#print axioms bookRadianRealClockAction
#print axioms bookRadianMarkedOrbitMap
#print axioms bookRadianMarkedOrbitLine
#print axioms book_radian_marked_orbit_line_zero
#print axioms book_radian_marked_orbit_line_add
#print axioms bookRadianMarkedAmbientOrbitJet
#print axioms book_radian_marked_orbit_map_smooth
#print axioms book_radian_marked_orbit_line_smooth
#print axioms book_radian_marked_orbit_line_has_jet_zero
#print axioms ActualRankTwoRadianMarkedNativeClockAudit.audit_radian_marked_native_rank_two_half_turn
#print axioms ActualRankTwoRadianMarkedNativeClockAudit.audit_radian_marked_native_rank_two_mixed_line_jet

end Cannas.ActualBookNearbyFree

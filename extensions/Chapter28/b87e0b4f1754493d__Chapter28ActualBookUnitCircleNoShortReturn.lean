import CannasHarness.Chapter28NativeRealActionNoShortReturn
import CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn
open CannasHarness.Chapter28NativeRealActionNoShortReturn
open CannasHarness.Chapter28ActualBookUnitPeriodDualLattice
open CannasHarness.Chapter28ActualBookUnitTorusNativeAtlas
open CannasHarness.Chapter28ActualBookUnitCircleAlongPrimitive
open CannasHarness.Chapter28ActualBookUnitCircleNativeInclusion
open CannasHarness.Chapter28ActualBookPrimitiveNativeHamiltonianRestriction

variable {n : ℕ} {M : Type*} [MulAction (ActualBookUnitTorus n) M]
local notation "T" => ActualBookUnitTorus n
local notation "C" => ActualBookUnitCircle
local notation "D" => (Fin n → ℝ)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IT" => 𝓘(ℝ,D)

/-- The literal book period-one restricted action, at the actual
real clock's additive phase; the original M is not replaced. -/
def actualBookUnitCircleRealAction (z : Fin n → ℤ) (tp : ℝ × M) : M :=
  actualBookCircleRestrictedAction z (actualBookUnitCircleClock tp.1,tp.2)

theorem actualBookUnitCircleRealAction_zero (z : Fin n → ℤ) (q : M) :
    actualBookUnitCircleRealAction z (0,q) = q := by
  change actualBookUnitCircleAlong z (actualBookUnitCircleClock 0) • q = q
  rw [actualBookUnitCircleClock_zero,map_one,one_smul]

theorem actualBookUnitCircleRealAction_add (z : Fin n → ℤ) (s t : ℝ) (q : M) :
    actualBookUnitCircleRealAction z (s+t,q) =
      actualBookUnitCircleRealAction z (s,actualBookUnitCircleRealAction z (t,q)) := by
  have hc : actualBookUnitCircleClock (s+t) = actualBookUnitCircleClock s * actualBookUnitCircleClock t := by
    unfold actualBookUnitCircleClock
    rw [AddCircle.coe_add]
    rfl
  change actualBookUnitCircleAlong z (actualBookUnitCircleClock (s+t)) • q =
    actualBookUnitCircleAlong z (actualBookUnitCircleClock s) •
      (actualBookUnitCircleAlong z (actualBookUnitCircleClock t) • q)
  rw [hc,map_mul,mul_smul]

/-- All phases of the very same original unit circle have real
representatives. This is a quotient identity, not another clock. -/
theorem actualBookUnitCircleRealAction_full_fixed_iff (z : Fin n → ℤ) (q : M) :
    (∀ t : ℝ, actualBookUnitCircleRealAction z (t,q) = q) ↔
      ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q := by
  constructor
  · intro h a
    obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective a.toAdd
    have ha : actualBookUnitCircleClock t = a := congrArg Multiplicative.ofAdd ht
    have hq := h t
    change actualBookCircleRestrictedAction z (actualBookUnitCircleClock t,q) = q at hq
    rwa [ha] at hq
  · exact fun h t ↦ h (actualBookUnitCircleClock t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local instance : ChartedSpace D T := actualBookUnitTorusChartedSpace n
local instance : ChartedSpace ℝ C := actualBookUnitCircleChartedSpace

omit [IsManifold (modelWithCornersSelf ℝ E) ∞ M] in
theorem actualBookUnitCircleRealAction_contMDiff (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) :
    ContMDiff (ModelWithCorners.prod IR IE) IE ∞ (actualBookUnitCircleRealAction (M:=M) z) := by
  have hClock : ContMDiff (ModelWithCorners.prod IR IE) (ModelWithCorners.prod IR IE) ∞
      (fun tp : ℝ × M ↦ (actualBookUnitCircleClock tp.1,tp.2)) :=
    (actualBookUnitCircleClock_contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  exact (actualBookCircleRestrictedAction_contMDiff z hAct).comp hClock

/-- At every actual original p, all short positive returns in a true
common native open neighborhood are exactly the full restricted-circle
fixed points. This holds also for an ineffective direction (including
z=0), because no additional action or primitive marking is used. -/
theorem exists_actualBookUnitCircle_short_returns_full_fixed (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : M) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E p).source ∧
      ∀ q ∈ U, ∀ h : ℝ, 0 < h → h < ε →
        (actualBookUnitCircleRealAction z (h,q) = q ↔ ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q) ∧
        (let b := chartAt E p
         let g : ℝ → E := fun t ↦ b (actualBookUnitCircleRealAction z (t,q))
         ‖g h - g 0 - h • deriv g 0‖ ≤ (1/2:ℝ) * ‖deriv g 0‖ * h) := by
  obtain ⟨ε,hε,U,hU,hp,hChart,h⟩ := exists_nativeRealAction_true_no_short_return
    (actualBookUnitCircleRealAction (M:=M) z) (actualBookUnitCircleRealAction_contMDiff z hAct)
    (actualBookUnitCircleRealAction_zero z) (actualBookUnitCircleRealAction_add z) p
  refine ⟨ε,hε,U,hU,hp,hChart,fun q hq t ht hlt ↦ ?_⟩
  obtain ⟨he,hb⟩ := h q hq t ht hlt
  exact ⟨he.trans (actualBookUnitCircleRealAction_full_fixed_iff z q),hb⟩

/-- A single true positive 1/m phase detects the whole circle
fixed set locally, simultaneously for every sufficiently large m on
the same genuine open domain. No minimum period or action kernel is
assumed here. -/
theorem exists_actualBookUnitCircle_finite_phase_detects_full_fixed (z : Fin n → ℤ)
    (hAct : ContMDiff (ModelWithCorners.prod IT IE) IE ∞ (fun gp : T × M ↦ gp.1 • gp.2)) (p : M) :
    ∃ N : ℕ, 1 < N ∧ ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ (chartAt E p).source ∧
      ∀ q ∈ U, ∀ m ≥ N,
        actualBookCircleRestrictedAction z (actualBookUnitCircleClock (1/(m:ℝ)),q) = q ↔
          ∀ a : C, actualBookCircleRestrictedAction z (a,q) = q := by
  obtain ⟨ε,hε,U,hU,hp,hChart,hB⟩ := exists_actualBookUnitCircle_short_returns_full_fixed z hAct p
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/ε))
  have hN1 : (1:ℝ) < (N:ℝ) := (le_max_left _ _).trans_lt hN
  have hN1' : 1 < N := by exact_mod_cast hN1
  refine ⟨N,hN1',U,hU,hp,hChart,fun q hq m hm ↦ ?_⟩
  have hmN : (N:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hm
  have hmP : (0:ℝ) < (m:ℝ) := zero_lt_one.trans (hN1.trans_le hmN)
  have ht : (1:ℝ)/ε < (m:ℝ) := ((le_max_right (1:ℝ) (1/ε)).trans_lt hN).trans_le hmN
  have h1m : (1:ℝ)/(m:ℝ) < ε := (div_lt_iff₀ hmP).mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp ht)
  exact (hB q hq (1/(m:ℝ)) (div_pos zero_lt_one hmP) h1m).1

#print axioms actualBookUnitCircleRealAction_zero
#print axioms actualBookUnitCircleRealAction_add
#print axioms actualBookUnitCircleRealAction_full_fixed_iff
#print axioms actualBookUnitCircleRealAction_contMDiff
#print axioms exists_actualBookUnitCircle_short_returns_full_fixed
#print axioms exists_actualBookUnitCircle_finite_phase_detects_full_fixed
end CannasHarness.Chapter28ActualBookUnitCircleNoShortReturn

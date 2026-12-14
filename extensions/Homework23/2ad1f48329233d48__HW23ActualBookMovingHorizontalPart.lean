import CannasHarness.HW23ActualBookMovingHaarOne
import CannasHarness.HW23NativeCartanComponentsSquare

/-! The horizontal part on the true nonfixed open set is constructed
directly in the original exterior algebra, using its actual normalized
Haar connection and actual radian generator. No quotient is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 95000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "Pure[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])
local notation "Conn[" act "]" => Subtype.val (hw23ActualBookMovingHaarOne act)

def hw23ActualBookMovingHorizontalPart
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (a : (Fms[h])) : (Fms[h]) := a - (Conn[h]) * (Ins[h]) a

theorem hw23ActualBookMovingWedge_insert_theta
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (a : (Fms[h])) :
    (Ins[h]) ((Conn[h]) * a) = a - (Conn[h]) * (Ins[h]) a := by
  have hs := invariantInsert_super IM (OpenM[h]) (circleOrbitField IM (OpenM[h])) (circleOrbitField_smooth IM (OpenM[h]) (TimeU[h]))
    (circleOrbitField_related IM (OpenM[h]) (TimeU[h]) (circleRotation_MDifferentiable_of_nativeTime (OpenM[h]) (TimeU[h])))
    (hw23ActualBookMovingHaarOne h).property a
  change (Ins[h]) ((Conn[h]) * a) = (Ins[h]) (Conn[h]) * a + (-1:ℝ)^1 • ((Conn[h]) * (Ins[h]) a) at hs
  simpa only [hw23ActualBookMovingHaarOne_insert h, one_mul, pow_one, neg_one_smul, sub_eq_add_neg]
    using hs

theorem hw23ActualBookMovingHorizontalPart_insert_zero
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (a : (Fms[h])) :
    (Ins[h]) (hw23ActualBookMovingHorizontalPart h a) = 0 := by
  have hi : (Ins[h]) ((Ins[h]) a) = 0 := actualCartanContraction_square_full (OpenM[h]) (TimeU[h]) a
  rw [hw23ActualBookMovingHorizontalPart, map_sub, hw23ActualBookMovingWedge_insert_theta h, hi,
    mul_zero,sub_zero,sub_self]

theorem hw23ActualBookMovingHorizontalPart_grade
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) {n : ℕ} (a : (Fms[h])) (ha : a ∈ (Pure[h]) n) :
    hw23ActualBookMovingHorizontalPart h a ∈ (Pure[h]) n := by
  cases n with
  | zero =>
    have he : (Ins[h]) a = 0 := invariantInsert_killZero IM (OpenM[h]) (circleOrbitField IM (OpenM[h]))
      (circleOrbitField_smooth IM (OpenM[h]) (TimeU[h]))
      (circleOrbitField_related IM (OpenM[h]) (TimeU[h]) (circleRotation_MDifferentiable_of_nativeTime (OpenM[h]) (TimeU[h]))) ha
    simpa only [hw23ActualBookMovingHorizontalPart,he,mul_zero,sub_zero] using ha
  | succ n =>
    apply Submodule.sub_mem _ ha
    have hi : (Ins[h]) a ∈ (Pure[h]) n := by
      simpa only [Nat.add_sub_cancel] using actualCartanContraction_lower_degree (OpenM[h]) (TimeU[h]) ha
    intro p
    change (Conn[h]).val p * ((Ins[h]) a).val p ∈ ⋀[ℝ]^(n+1) _
    simpa only [Nat.add_comm 1 n] using fibre_wedge
      ((hw23ActualBookMovingHaarOne h).property p) (hi p)

theorem hw23ActualBookMovingHorizontalPart_ordinaryD
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) {n : ℕ} (a : (Fms[h])) (ha : a ∈ (Pure[h]) n) :
    (Der[h]) (hw23ActualBookMovingHorizontalPart h a) =
      (Der[h]) a - (Der[h]) (Conn[h]) * (Ins[h]) a - (Conn[h]) * (Ins[h]) ((Der[h]) a) := by
  have hi := actualCartanContraction_lower_degree (OpenM[h]) (TimeU[h]) ha
  have hw := nativeOrdinaryD_super (OpenM[h]) (circleRotation_C2_of_nativeTime (OpenM[h]) (TimeU[h]))
    (hw23ActualBookMovingHaarOne h).property hi
  change (Der[h]) ((Conn[h]) * (Ins[h]) a) = (Der[h]) (Conn[h]) * (Ins[h]) a + (-1:ℝ)^1 • ((Conn[h]) * (Der[h]) ((Ins[h]) a)) at hw
  have hm := actualCartanMixed_anticommute (OpenM[h]) (TimeU[h]) a
  have e : (-1:ℝ)^1 • ((Conn[h]) * (Der[h]) ((Ins[h]) a)) =
      (Conn[h]) * (Ins[h]) ((Der[h]) a) := by
    apply Subtype.ext
    funext p
    have hr : ((Der[h]) ((Ins[h]) a)).val p =
        -(((Ins[h]) ((Der[h]) a)).val p) :=
      congrArg (fun z : Fms[h] => z.val p) hm
    change (-1:ℝ)^1 • ((Conn[h]).val p * ((Der[h]) ((Ins[h]) a)).val p) =
      (Conn[h]).val p * ((Ins[h]) ((Der[h]) a)).val p
    rw [hr,pow_one,neg_one_smul,mul_neg,neg_neg]
  rw [hw23ActualBookMovingHorizontalPart,map_sub,hw,e]
  abel

#print axioms hw23ActualBookMovingWedge_insert_theta
#print axioms hw23ActualBookMovingHorizontalPart_insert_zero
#print axioms hw23ActualBookMovingHorizontalPart_grade
#print axioms hw23ActualBookMovingHorizontalPart_ordinaryD
end CannasHarness.HW23

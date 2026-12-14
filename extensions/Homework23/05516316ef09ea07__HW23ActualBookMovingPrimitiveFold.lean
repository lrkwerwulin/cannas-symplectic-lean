import CannasHarness.HW23ActualBookMovingHorizontalPart
import CannasHarness.HW23ActualBookMovingHaarCurvature

/-! The finite geometric Horner fold of the true horizontal real
coefficients stays smooth, invariant and horizontal on the original
moving locus. Its summands have the literal geometric degrees. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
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
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "Pure[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])
local notation "Conn[" act "]" => Subtype.val (hw23ActualBookMovingHaarOne act)
local notation "Curv[" act "]" => Subtype.val (hw23ActualBookMovingHaarCurvature act)

def hw23ActualBookMovingPrimitiveFold
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) : ℕ → (Fms[h])
  | 0 => 0
  | n + 1 => hw23ActualBookMovingHorizontalPart h (C n) +
    (Curv[h]) * hw23ActualBookMovingPrimitiveFold h C n

theorem hw23ActualBookMovingPrimitiveFold_insert_zero
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) (n : ℕ) :
    (Ins[h]) (hw23ActualBookMovingPrimitiveFold h C n) = 0 := by
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    have hm := invariantInsert_super IM (OpenM[h]) (circleOrbitField IM (OpenM[h])) (circleOrbitField_smooth IM (OpenM[h]) (TimeU[h]))
      (circleOrbitField_related IM (OpenM[h]) (TimeU[h]) (circleRotation_MDifferentiable_of_nativeTime (OpenM[h]) (TimeU[h])))
      (hw23ActualBookMovingHaarCurvature h).property (hw23ActualBookMovingPrimitiveFold h C n)
    change (Ins[h]) ((Curv[h]) * hw23ActualBookMovingPrimitiveFold h C n) =
      (Ins[h]) (Curv[h]) * hw23ActualBookMovingPrimitiveFold h C n +
        (-1:ℝ)^2 • ((Curv[h]) * (Ins[h]) (hw23ActualBookMovingPrimitiveFold h C n)) at hm
    rw [hw23ActualBookMovingHaarCurvature_insert_zero h, ih, zero_mul, mul_zero, smul_zero, add_zero] at hm
    rw [hw23ActualBookMovingPrimitiveFold, map_add, hw23ActualBookMovingHorizontalPart_insert_zero h, hm, zero_add]

theorem hw23ActualBookMovingPrimitiveFold_grade
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (C : ℕ → (Fms[h])) (n : ℕ)
    (hc : ∀ i ≤ n, C i ∈ (Pure[h]) (2*i)) :
    hw23ActualBookMovingPrimitiveFold h C (n+1) ∈ (Pure[h]) (2*n) := by
  induction n with
  | zero =>
    simpa only [hw23ActualBookMovingPrimitiveFold,mul_zero,add_zero] using
      hw23ActualBookMovingHorizontalPart_grade h (C 0) (hc 0 (by omega))
  | succ n ih =>
    rw [hw23ActualBookMovingPrimitiveFold]
    apply Submodule.add_mem _ (hw23ActualBookMovingHorizontalPart_grade h (C (n+1)) (hc _ (by omega)))
    have hf := ih (fun i hi => hc i (by omega))
    intro p
    have he := fibre_wedge ((hw23ActualBookMovingHaarCurvature h).property p) (hf p)
    have hi : 2 + 2*n = 2*(n+1) := by omega
    rwa [hi] at he

theorem hw23ActualBookMovingCurvature_times_ordinaryD
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    {n : ℕ} (a : (Fms[h])) (ha : a ∈ (Pure[h]) n) :
    (Der[h]) ((Curv[h])*a) = (Curv[h]) * (Der[h]) a := by
  have hb := nativeOrdinaryD_super (OpenM[h]) (circleRotation_C2_of_nativeTime (OpenM[h]) (TimeU[h]))
    (hw23ActualBookMovingHaarCurvature h).property ha
  change (Der[h]) ((Curv[h])*a) = (Der[h]) (Curv[h]) * a + (-1:ℝ)^2 • ((Curv[h]) * (Der[h]) a) at hb
  have hβ : (Der[h]) (Curv[h]) = 0 := actualCartanOrdinary_square_full (OpenM[h]) (TimeU[h]) (Conn[h])
  rw [hβ,zero_mul,zero_add] at hb
  have e : (-1:ℝ)^2 = 1 := by norm_num
  simpa only [e,one_smul] using hb

#print axioms hw23ActualBookMovingPrimitiveFold_insert_zero
#print axioms hw23ActualBookMovingPrimitiveFold_grade
#print axioms hw23ActualBookMovingCurvature_times_ordinaryD
end CannasHarness.HW23

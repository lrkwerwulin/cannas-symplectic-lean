import CannasHarness.HW23ExteriorTopInsertionSeparation
import CannasHarness.HW23ActualBookMovingHaarOne

/-! Every actual horizontally annihilated top form on the nonfixed open
submanifold is zero. The original X is nonzero there by the genuine
open inclusion, not by a freeness or codimension premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 80000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "N" => Module.finrank ℝ E

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMoving_ownOrbitField_ne_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (p : hw23ActualBookMovingOpen h) :
    circleOrbitField IM (hw23ActualBookMovingOpen h) p ≠ 0 := by
  intro hz
  have e : mfderiv IM IM (Subtype.val : hw23ActualBookMovingOpen h → M) p
      (circleOrbitField IM (hw23ActualBookMovingOpen h) p) =
      circleOrbitField IM M (p : M) :=
    hw23ActualBookMoving_tangentIncl_orbit h p
  rw [hz,map_zero] at e
  exact ((hw23ActualBookMovingOpen_iff_orbitField_ne_zero h (p : M)).mp p.property) e.symm

theorem hw23ActualBookMoving_empty_of_finrank_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (hdim : N = 0) :
    IsEmpty (hw23ActualBookMovingOpen h) := ⟨fun p => by
  let x : E := circleOrbitField IM (hw23ActualBookMovingOpen h) p
  letI : Nontrivial E := ⟨⟨x,0,hw23ActualBookMoving_ownOrbitField_ne_zero h p⟩⟩
  have hn : 0 < N := Module.finrank_pos
  exact (Nat.lt_irrefl 0) (hdim ▸ hn)⟩

theorem hw23ActualBookMoving_horizontalTop_pointwise_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (a : formDegree IM (hw23ActualBookMovingOpen h) (invariantForms IM (hw23ActualBookMovingOpen h)) N)
    (hi : ∀ p : hw23ActualBookMovingOpen h,
      fibreInsert (evalVector (E:=E) (circleOrbitField IM (hw23ActualBookMovingOpen h) p))
        (a.val.val p) = 0) :
    a = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext p
  change a.val.val p = 0
  let x : E := circleOrbitField IM (hw23ActualBookMovingOpen h) p
  exact hw23ExteriorTop_zero_of_insert_nonzero (E:=E) (n:=N) rfl x
    (hw23ActualBookMoving_ownOrbitField_ne_zero h p) _ (a.property p) (hi p)

theorem hw23ActualBookMoving_horizontalTop_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (a : formDegree IM (hw23ActualBookMovingOpen h) (invariantForms IM (hw23ActualBookMovingOpen h)) N)
    (hi : actualCartanContraction (hw23ActualBookMovingOpen h)
      (hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth h)) a.val = 0) :
    a = 0 := by
  apply hw23ActualBookMoving_horizontalTop_pointwise_zero h a
  intro p
  exact congrArg (fun f : invariantForms IM (hw23ActualBookMovingOpen h) => f.val p) hi

#print axioms hw23ActualBookMoving_ownOrbitField_ne_zero
#print axioms hw23ActualBookMoving_empty_of_finrank_zero
#print axioms hw23ActualBookMoving_horizontalTop_pointwise_zero
#print axioms hw23ActualBookMoving_horizontalTop_zero
end CannasHarness.HW23

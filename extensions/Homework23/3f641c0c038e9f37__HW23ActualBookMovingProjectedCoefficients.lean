import CannasHarness.HW23ActualOrdinaryFormDegreeOperators
import CannasHarness.HW23ActualBookMovingRestrictOrdinaryD
import CannasHarness.HW23OriginalClosedExponentRealParts

/-! Extract the original geometric-degree-and-polynomial-exponent diagonal
from an arbitrary literal Cartan cycle, then restrict to the true smooth
moving locus. The adjacent identities used by the finite primitive follow
from the actual closedness. No total-degree hypothesis is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth
open scoped CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Cartan" => equivariant IM M
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "PureU[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeM[" act "]" => hw23StockCircle_time_smooth act
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Ins[" act "]" => actualCartanContraction (OpenM[act]) (TimeU[act])
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])

omit [FiniteDimensional ℝ E] in
def hw23ActualBookMovingProjectedCoefficient
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (k i : ℕ) : (Fms[h]) :=
  hw23ActualBookMovingRestrictForms h (hw23ActualFormGrade (2*i) (hw23ActualCoeffWith (k-i) r q))

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMovingProjectedCoefficient_grade
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (k i : ℕ) :
    hw23ActualBookMovingProjectedCoefficient h r q k i ∈ (PureU[h]) (2*i) :=
  hw23ActualBookMovingRestrictForms_grade h _ (hw23ActualFormGrade_mem _ _)

theorem hw23ActualBookMovingProjectedCoefficient_recurrence
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (k i : ℕ) (hi : i < k)
    (hq : actualCartanDifferential M (TimeM[h]) q = 0) :
    (Der[h]) (hw23ActualBookMovingProjectedCoefficient h r q k i) =
      (Ins[h]) (hw23ActualBookMovingProjectedCoefficient h r q k (i+1)) := by
  let j := k-(i+1)
  let d := actualCartanOrdinary M (TimeM[h])
  let c := actualCartanContraction M (TimeM[h])
  let R := hw23ActualBookMovingRestrictForms h
  have hr : d (hw23ActualCoeffWith (j+1) r q) = c (hw23ActualCoeffWith j r q) :=
    hw23ActualClosedCartan_realCoeff_d_succ (TimeM[h]) r q hq j
  let a := hw23ActualFormGrade (2*i) (hw23ActualCoeffWith (j+1) r q)
  let b := hw23ActualFormGrade (2*(i+1)) (hw23ActualCoeffWith j r q)
  have hp := congrArg (hw23ActualFormGrade (2*i+1)) hr
  have hd : hw23ActualFormGrade (2*i+1) (d (hw23ActualCoeffWith (j+1) r q)) = d a :=
    hw23ActualFormGrade_ordinaryD (TimeM[h]) (2*i) (hw23ActualCoeffWith (j+1) r q)
  have hc : hw23ActualFormGrade (2*i+1) (c (hw23ActualCoeffWith j r q)) = c b := by
    have ee := hw23ActualFormGrade_contraction (TimeM[h]) (2*i+1) (hw23ActualCoeffWith j r q)
    have e : 2*i+1+1 = 2*(i+1) := by omega
    rw [e] at ee
    exact ee
  have eq : d a = c b := (hd.symm.trans hp).trans hc
  have ej : k-i = j+1 := by dsimp only [j]; omega
  have ha : a ∈ Pure (2*i) := hw23ActualFormGrade_mem _ _
  unfold hw23ActualBookMovingProjectedCoefficient
  rw [ej]
  change (Der[h]) (R a) = (Ins[h]) (R b)
  exact (hw23ActualBookMovingRestrictForms_ordinaryD h a ha).symm.trans
    ((congrArg R eq).trans (hw23ActualBookMovingRestrictForms_insertion h b))

omit [FiniteDimensional ℝ E] in
theorem hw23ActualBookMovingProjectedCoefficient_top
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (k : ℕ) :
    hw23ActualBookMovingProjectedCoefficient h r q k k =
      hw23ActualBookMovingRestrictForms h (hw23ActualFormGrade (2*k) (hw23ActualCoeffWith 0 r q)) := by
  rw [hw23ActualBookMovingProjectedCoefficient,Nat.sub_self]

#print axioms hw23ActualBookMovingProjectedCoefficient_grade
#print axioms hw23ActualBookMovingProjectedCoefficient_recurrence
#print axioms hw23ActualBookMovingProjectedCoefficient_top
end CannasHarness.HW23

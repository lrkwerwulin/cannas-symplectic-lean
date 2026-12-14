import CannasHarness.HW23ActualBookMovingProjectedCoefficients
import CannasHarness.HW23ActualBookMovingPrimitiveTelescoping

/-! No metric is given: the actual Haar connection and its finite geometric
primitive prove real/imaginary ordinary top exactness for an arbitrary
literal closed original Cartan tensor on its actual nonfixed complement. -/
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
  [SecondCountableTopology M] [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
local notation "Cartan" => equivariant IM M
local notation "OpenM[" act "]" => hw23ActualBookMovingOpen act
local notation "Fms[" act "]" => invariantForms IM (OpenM[act])
local notation "PureU[" act "]" => formDegree IM (OpenM[act]) (Fms[act])
local notation "TimeM[" act "]" => hw23StockCircle_time_smooth act
local notation "TimeU[" act "]" => hw23StockCircle_time_smooth (hw23ActualBookMoving_action_smooth act)
local notation "Der[" act "]" => actualCartanOrdinary (OpenM[act]) (TimeU[act])

theorem hw23ActualBookMoving_originalRealTop_exact
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (hq : actualCartanDifferential M (TimeM[h]) q = 0) (n : ℕ)
    (hn : Module.finrank ℝ E = 2*(n+1)) :
    ∃ b : (PureU[h]) (2*n+1), (Der[h]) b.val =
      hw23ActualBookMovingRestrictForms h (hw23ActualFormGrade (2*(n+1)) (hw23ActualCoeffWith 0 r q)) := by
  let C := hw23ActualBookMovingProjectedCoefficient h r q (n+1)
  have hc : ∀ i ≤ n+1, C i ∈ (PureU[h]) (2*i) :=
    fun i _ => hw23ActualBookMovingProjectedCoefficient_grade h r q (n+1) i
  have hd (i : ℕ) (hi : i ≤ n) :=
    hw23ActualBookMovingProjectedCoefficient_recurrence h r q (n+1) i (Nat.lt_succ_of_le hi) hq
  obtain ⟨hg,he⟩ := hw23ActualBookMovingPrimitive_exact h C n hn hc hd
  refine ⟨⟨hw23ActualBookMovingPrimitive h C n,hg⟩,?_⟩
  exact he.trans (hw23ActualBookMovingProjectedCoefficient_top h r q (n+1))

omit [SecondCountableTopology M] in
theorem hw23ActualBookMoving_originalTop_dim_zero
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (r : ℂ →ₗ[ℝ] ℝ) (q : Cartan) (hn : Module.finrank ℝ E = 0) :
    hw23ActualBookMovingRestrictForms h (hw23ActualFormGrade 0 (hw23ActualCoeffWith 0 r q)) = 0 := by
  letI : IsEmpty (OpenM[h]) := hw23ActualBookMoving_empty_of_finrank_zero h hn
  apply Subtype.ext
  funext p
  exact isEmptyElim p

#print axioms hw23ActualBookMoving_originalRealTop_exact
#print axioms hw23ActualBookMoving_originalTop_dim_zero
end CannasHarness.HW23

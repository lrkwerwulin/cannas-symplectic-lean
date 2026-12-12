import CannasHarness.Chapter20ActualHW15LegendreGraphLagrangian
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ContinuousAlternatingMap
open scoped ContDiff
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_8_Geometry

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)
local notation "I" => (fun (F : V → ℝ) (p : V) => (p,fderiv ℝ F p))

theorem literalGraphActualEmbeddedModel {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ g : P ≃ₜ P, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧
      Set.range (I F) = {z : P | (g z).2 = 0} :=
  ⟨hw15GraphStraightening V hF,(hw15GraphStraightening_smooth V hF).1,
    (hw15GraphStraightening_smooth V hF).2,
    hw15LegendreGraph_is_exact_zero_locus V hF⟩

theorem literalGraphBothExactPullbacks {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ((fun p : V => (hw15FirstTautological V (I F p)).compContinuousLinearMap (fderiv ℝ (I F) p)) =
      extDeriv (fun p : V => constOfIsEmpty ℝ V (Fin 0) (F p))) ∧
    ((fun p : V => (hw15SecondTautological V (I F p)).compContinuousLinearMap (fderiv ℝ (I F) p)) =
      extDeriv (fun p : V => constOfIsEmpty ℝ V (Fin 0) (fderiv ℝ F p p - F p))) :=
  ⟨homework15_8_first_tautological_graph_pullback V hF,
    homework15_8_second_tautological_graph_pullback V hF⟩

theorem literalGraphTangentBothLagrangian {F : V → ℝ} (hF : ContDiff ℝ ∞ F) (p : V) (w : P) :
    ((∀ v : V, (extDeriv (hw15FirstTautological V) (I F p))
       ![fderiv ℝ (I F) p v,w] = 0) ↔ w ∈ Set.range (fderiv ℝ (I F) p)) ∧
    ((∀ v : V, (extDeriv (hw15SecondTautological V) (I F p))
       ![fderiv ℝ (I F) p v,w] = 0) ↔ w ∈ Set.range (fderiv ℝ (I F) p)) :=
  homework15_8_graph_tangent_lagrangian_both V hF p w

#print axioms literalGraphActualEmbeddedModel
#print axioms literalGraphBothExactPullbacks
#print axioms literalGraphTangentBothLagrangian
end CannasHarness.Audit.HW15_8_Geometry

import CannasHarness.Chapter20ActualHW15DualCotangentSign
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ContinuousAlternatingMap
open CannasHarness.Legendre.Ch20
namespace CannasHarness.Audit.HW15_7

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "D" => (V →L[ℝ] ℝ)
local notation "P" => (V × D)

theorem literalPairedTautologicalValues (p v : V) (ℓ ξ : D) :
    hw15FirstTautological V (p,ℓ) (fun _ => (v,ξ)) = ℓ v ∧
    hw15SecondTautological V (p,ℓ) (fun _ => (v,ξ)) = ξ p :=
  ⟨hw15FirstTautological_eval V _ _,hw15SecondTautological_eval V _ _⟩

theorem literalCotangentSwitchPullback (z : P) (w : Fin 1 → P) :
    hw15SecondTautological V z w =
      hw15FirstTautological D (hw15DualCotangentSwitch V z)
        (fun i => hw15DualCotangentSwitch V (w i)) :=
  hw15SecondTautological_is_actual_dual_pullback V z w

theorem literalPairingExteriorDerivativeAndSymplecticSign :
    (hw15FirstTautological V =
      extDeriv (fun z : P => constOfIsEmpty ℝ P (Fin 0) (z.2 z.1)) -
        hw15SecondTautological V) ∧
    (extDeriv (hw15FirstTautological V) = -extDeriv (hw15SecondTautological V)) :=
  ⟨homework15_7_first_tautological_eq_dPairing_sub_second V,
    homework15_7_first_canonical_eq_neg_second V⟩

#print axioms literalPairedTautologicalValues
#print axioms literalCotangentSwitchPullback
#print axioms literalPairingExteriorDerivativeAndSymplecticSign
end CannasHarness.Audit.HW15_7

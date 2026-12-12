import CannasHarness.Chapter28ActualBookFreeCoframe
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
namespace CannasHarness.Chapter28ActualBookFreeCovectors
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet

variable {J : Type} [Fintype J]
local notation "D" => (CircleProductModel J)
local notation "V" => (J→ℝ)
local notation "D'" => (D→L[ℝ]ℝ)

/-- Real basis of the genuine Lie tangent, obtained from the
ACTUAL native differential of the period-one exponential. -/
def actualBookFreePeriodBasis : Basis J ℝ D :=
  (Pi.basisFun ℝ J).map
    (LinearEquiv.ofBijective (actualStockPeriodExponentialJet (K:=J)).toLinearMap
      actualStockPeriodExponentialJet_bijective)

theorem actualBookFreePeriodBasis_apply [DecidableEq J] (j : J) :
    actualBookFreePeriodBasis j=actualStockPeriodExponentialJet (Pi.single j (1:ℝ)) := by
  unfold actualBookFreePeriodBasis
  rw [Basis.map_apply,Pi.basisFun_apply]
  rfl

/-- Actual continuous cotangent coordinates are evaluation
on the original calibrated period-one vectors. -/
def actualBookFreeMomentumCoordinates : D'≃L[ℝ]V :=
  (((actualBookFreePeriodBasis (J:=J)).constr ℝ (M':=ℝ)).trans
    (LinearMap.toContinuousLinearMap : (D→ₗ[ℝ]ℝ)≃ₗ[ℝ]D')).symm.toContinuousLinearEquiv

theorem actualBookFreeMomentumCoordinates_apply (α : D') (j : J) :
    actualBookFreeMomentumCoordinates α j=α (actualBookFreePeriodBasis j) := by
  let E := ((actualBookFreePeriodBasis (J:=J)).constr ℝ (M':=ℝ)).trans
    (LinearMap.toContinuousLinearMap : (D→ₗ[ℝ]ℝ)≃ₗ[ℝ]D')
  let a := actualBookFreeMomentumCoordinates α
  have h : E a=α := E.apply_symm_apply α
  have he := congrArg (fun f : D'↦f (actualBookFreePeriodBasis j)) h
  change ((actualBookFreePeriodBasis (J:=J)).constr ℝ a)
    (actualBookFreePeriodBasis j)=α (actualBookFreePeriodBasis j) at he
  rw [Basis.constr_basis] at he
  exact he

/-- The exact real covector pairing, rewritten in actual
coordinate momenta and the actual normalized angular velocities. -/
theorem actualBookFreeMomentum_eval_periodSum (α : D') (u : V) :
    α (actualStockPeriodExponentialJet u)=
      ∑j : J,u j*actualBookFreeMomentumCoordinates α j := by
  classical
  have h : ∑j : J,u j • Pi.single j (1:ℝ)=u := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply] using
      (Pi.basisFun ℝ J).sum_repr u
  calc
    α (actualStockPeriodExponentialJet u)=
        α (actualStockPeriodExponentialJet (∑j : J,u j • Pi.single j (1:ℝ))) :=
      congrArg (fun v : V↦α (actualStockPeriodExponentialJet v)) h.symm
    _=_ := by
      simp only [map_sum,map_smul,smul_eq_mul,actualBookFreeMomentumCoordinates_apply,
        actualBookFreePeriodBasis_apply]

end CannasHarness.Chapter28ActualBookFreeCovectors

import CannasHarness.Chapter24ActualWeightedProjectiveEffectivization
import CannasHarness.Chapter24ActualWeightedChosenPivotOverlap

/-! Cannas da Silva §24.5. The actual fixed local root and the actual
corrected forward/reverse representative functions are compatible
with dividing out the common weight gcd. The selected effective
phase is exactly the power of the selected old phase. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 285000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedEffectiveLifts

open Chapter24EffectiveWeightedProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedPivotTransitions Chapter24ActualWeightedPivotInverse
  Chapter24ActualWeightedLocalEffectivization Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ}

/-- This is an identity of the very same fixed logarithmic branch,
not the existence of an unspecified choice of effective root. -/
theorem actualWeightedCenteredRoot_mul_power (d k : ℕ) (hd : 0 < d) (hk : 0 < k) (a t : ℂ) :
    centeredRoot (d*k) a t ^ d = centeredRoot k a t := by
  unfold centeredRoot
  rw [← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  push_cast
  field_simp [hdC,hkC]

theorem actualWeightedCenteredRoot_effective_power (w : Fin n → ℕ) (j : Fin n)
    (hd : 0 < commonWeightGcd w) (hj : 0 < effectiveWeights w j) (a t : ℂ) :
    centeredRoot (w j) a t ^ commonWeightGcd w = centeredRoot (effectiveWeights w j) a t := by
  rw [weight_factor_exact w j]
  exact actualWeightedCenteredRoot_mul_power (commonWeightGcd w) (effectiveWeights w j) hd hj a t

theorem actualWeightedCrossPivotByRoot_effective (w : Fin n → ℕ) (i j : Fin n)
    (c : ℂ) (a : Transverse i) :
    actualWeightedCrossPivotByRoot (effectiveWeights w) i j (c ^ commonWeightGcd w) a =
      actualWeightedCrossPivotByRoot w i j c a := by
  funext k
  change (c^commonWeightGcd w)⁻¹ ^ effectiveWeights w k.val * (sliceVector i a).val k.val =
      c⁻¹ ^ w k.val * (sliceVector i a).val k.val
  rw [← inv_pow,← pow_mul,← weight_factor_exact]

theorem actualWeightedPivotForwardRoot_effective_power (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hj : 0 < effectiveWeights w j) (x a : Transverse i) :
    actualWeightedPivotForwardRoot w i j x a ^ commonWeightGcd w =
      actualWeightedPivotForwardRoot (effectiveWeights w) i j x a :=
  actualWeightedCenteredRoot_effective_power w j hd hj _ _

theorem actualWeightedPivotForward_effective (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hj : 0 < effectiveWeights w j) (x a : Transverse i) :
    actualWeightedPivotForward (effectiveWeights w) i j x a =
      actualWeightedPivotForward w i j x a := by
  unfold actualWeightedPivotForward
  rw [← actualWeightedPivotForwardRoot_effective_power w i j hd hj x a,
    actualWeightedCrossPivotByRoot_effective]

theorem actualWeightedPivotReverseCenter_effective (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hj : 0 < effectiveWeights w j) (x : Transverse i) :
    actualWeightedPivotReverseCenter (effectiveWeights w) i j x =
      actualWeightedPivotReverseCenter w i j x :=
  congrArg (fun a : Transverse j => (sliceVector j a).val i)
    (actualWeightedPivotForward_effective w i j hd hj x x)

theorem actualWeightedPivotReversePhase_effective_power (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hi : 0 < effectiveWeights w i)
    (hj : 0 < effectiveWeights w j) (x : Transverse i) :
    actualWeightedPivotReversePhase w i j x ^ commonWeightGcd w =
      actualWeightedPivotReversePhase (effectiveWeights w) i j x := by
  let b := actualWeightedPivotReverseCenter w i j x
  let B := actualWeightedPivotReverseCenter (effectiveWeights w) i j x
  have hB : B = b := actualWeightedPivotReverseCenter_effective w i j hd hj x
  change (actualWeightedPivotForwardRoot w i j x x * centeredRoot (w i) b b)⁻¹ ^ commonWeightGcd w =
    (actualWeightedPivotForwardRoot (effectiveWeights w) i j x x *
       centeredRoot (effectiveWeights w i) B B)⁻¹
  rw [inv_pow,mul_pow,actualWeightedPivotForwardRoot_effective_power w i j hd hj x x,
    actualWeightedCenteredRoot_effective_power w i hd hi b b,hB]

theorem actualWeightedPivotReverseRoot_effective_power (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hi : 0 < effectiveWeights w i)
    (hj : 0 < effectiveWeights w j) (x : Transverse i) (a : Transverse j) :
    actualWeightedPivotReverseRoot w i j x a ^ commonWeightGcd w =
      actualWeightedPivotReverseRoot (effectiveWeights w) i j x a := by
  unfold actualWeightedPivotReverseRoot
  rw [mul_pow,actualWeightedPivotReversePhase_effective_power w i j hd hi hj x,
    actualWeightedCenteredRoot_effective_power w i hd hi,
    actualWeightedPivotReverseCenter_effective w i j hd hj x]

theorem actualWeightedPivotReverse_effective (w : Fin n → ℕ) (i j : Fin n)
    (hd : 0 < commonWeightGcd w) (hi : 0 < effectiveWeights w i)
    (hj : 0 < effectiveWeights w j) (x : Transverse i) (a : Transverse j) :
    actualWeightedPivotReverse (effectiveWeights w) i j x a =
      actualWeightedPivotReverse w i j x a := by
  unfold actualWeightedPivotReverse
  rw [← actualWeightedPivotReverseRoot_effective_power w i j hd hi hj x a,
    actualWeightedCrossPivotByRoot_effective]

variable {w : Fin n → ℕ} {i j : Fin n} {v : Transverse i} {u : Transverse j}
  {r s : ℝ} {x : Transverse i} {y : Transverse j}

/-- The effective representative formula uses the literal powered
old target phase, not a separately selected target lift. -/
def actualWeightedChosenEffectiveForward (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    Transverse i → Transverse j :=
  fun a => residualScale (effectiveWeights w) j (actualWeightedResidual_effectivePower w j m.phase)
    (actualWeightedPivotForward (effectiveWeights w) i j x a)

def actualWeightedChosenEffectiveReverse (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    Transverse j → Transverse i :=
  fun b => actualWeightedPivotReverse (effectiveWeights w) i j x
    (residualScale (effectiveWeights w) j (actualWeightedResidual_effectivePower w j m.phase)⁻¹ b)

theorem actualWeightedChosenEffectiveForward_eq
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (hd : 0 < commonWeightGcd w) (hj : 0 < effectiveWeights w j) (a : Transverse i) :
    actualWeightedChosenEffectiveForward m a = m.map a := by
  unfold actualWeightedChosenEffectiveForward
  rw [actualWeightedPivotForward_effective w i j hd hj x a,
    actualWeightedResidual_effectivePower_action w j m.phase,m.forward_eq]

theorem actualWeightedChosenEffectiveReverse_eq
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (hd : 0 < commonWeightGcd w) (hi : 0 < effectiveWeights w i)
    (hj : 0 < effectiveWeights w j) (b : Transverse j) :
    actualWeightedChosenEffectiveReverse m b = m.map.symm b := by
  unfold actualWeightedChosenEffectiveReverse
  rw [← map_inv,actualWeightedResidual_effectivePower_action w j m.phase⁻¹,
    actualWeightedPivotReverse_effective w i j hd hi hj x,m.reverse_eq]

/-- The effective formulas are the exact same smooth mutually inverse
lifts on the actual old matched source and target opens. -/
theorem actualWeightedChosenEffectiveMatched
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y)
    (hd : 0 < commonWeightGcd w) (hi : 0 < effectiveWeights w i) (hj : 0 < effectiveWeights w j) :
    let F := actualWeightedChosenEffectiveForward m
    let G := actualWeightedChosenEffectiveReverse m
    MapsTo F m.map.source m.map.target ∧ MapsTo G m.map.target m.map.source ∧
      EqOn (G ∘ F) id m.map.source ∧ EqOn (F ∘ G) id m.map.target ∧
      ContDiffOn ℂ ∞ F m.map.source ∧ ContDiffOn ℂ ∞ G m.map.target ∧
      F '' m.map.source = m.map.target := by
  have hF : actualWeightedChosenEffectiveForward m = (m.map : Transverse i → Transverse j) :=
    funext (actualWeightedChosenEffectiveForward_eq m hd hj)
  have hG : actualWeightedChosenEffectiveReverse m = (m.map.symm : Transverse j → Transverse i) :=
    funext (actualWeightedChosenEffectiveReverse_eq m hd hi hj)
  dsimp only
  rw [hF,hG]
  exact ⟨m.map.mapsTo,m.map.symm.mapsTo,fun _ ha => m.map.left_inv ha,
    fun _ hb => m.map.right_inv hb,m.forward_smooth,m.reverse_smooth,m.map.image_source_eq_target⟩

#print axioms actualWeightedCenteredRoot_mul_power
#print axioms actualWeightedCenteredRoot_effective_power
#print axioms actualWeightedCrossPivotByRoot_effective
#print axioms actualWeightedPivotForwardRoot_effective_power
#print axioms actualWeightedPivotForward_effective
#print axioms actualWeightedPivotReversePhase_effective_power
#print axioms actualWeightedPivotReverseRoot_effective_power
#print axioms actualWeightedPivotReverse_effective
#print axioms actualWeightedChosenEffectiveForward_eq
#print axioms actualWeightedChosenEffectiveReverse_eq
#print axioms actualWeightedChosenEffectiveMatched

end CannasHarness.Chapter24ActualWeightedEffectiveLifts

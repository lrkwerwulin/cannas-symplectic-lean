import CannasHarness.Chapter24EffectiveWeightedProjectivization
import CannasHarness.Chapter24ActualWeightedStabilizerChart
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Cannas da Silva §24.5. Effectivization on the actual complex affine
pivot charts. The original residual groups and actual point stabilizers
map by the literal common-divisor power with its actual complex kernel. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 295000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedLocalEffectivization

open Chapter24EffectiveWeightedProjectivization Chapter24WeightedFiniteCoordinateChart
  Chapter24ActualWeightedResidualBall Chapter24ActualWeightedStabilizerChart

variable {n : ℕ}

/-- Take the actual d-th root of a nonzero complex unit via its
principal logarithm; only existence, not continuity, is needed. -/
private theorem complexUnit_power_surjective (d : ℕ) (hd : 0 < d) :
    Surjective (fun c : ℂˣ => c ^ d) := by
  intro c
  let a := Complex.exp (Complex.log (c : ℂ) / (d : ℂ))
  let A := Units.mk0 a (Complex.exp_ne_zero _)
  refine ⟨A,Units.ext ?_⟩
  change a ^ d = (c : ℂ)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  unfold a
  rw [← Complex.exp_nat_mul,mul_comm (d : ℂ),div_mul_cancel₀ _ hdC,Complex.exp_log (Units.ne_zero c)]

/-- Literal power of the same complex unit, into the actual residual
group of the effective pivot. -/
def actualWeightedResidual_effectivePower (w : Fin n → ℕ) (i : Fin n) :
    Residual w i →* Residual (effectiveWeights w) i where
  toFun g := ⟨g.val ^ commonWeightGcd w,by
    apply (mem_rootsOfUnity (effectiveWeights w i) _).2
    rw [← pow_mul,← weight_factor_exact]
    exact (mem_rootsOfUnity (w i) g.val).1 g.property⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' g h := Subtype.ext (mul_pow g.val h.val _)

theorem actualWeightedResidual_effectivePower_surjective (w : Fin n → ℕ) (i : Fin n)
    (hd : 0 < commonWeightGcd w) :
    Surjective (actualWeightedResidual_effectivePower w i) := by
  intro g
  obtain ⟨c,hc⟩ := complexUnit_power_surjective (commonWeightGcd w) hd g.val
  change c ^ commonWeightGcd w = g.val at hc
  have hp : c ∈ rootsOfUnity (w i) ℂ := by
    apply (mem_rootsOfUnity (w i) c).2
    rw [weight_factor_exact w i,pow_mul,hc]
    exact (mem_rootsOfUnity (effectiveWeights w i) g.val).1 g.property
  exact ⟨⟨c,hp⟩,Subtype.ext hc⟩

theorem actualWeightedResidual_effectivePower_action (w : Fin n → ℕ) (i : Fin n)
    (g : Residual w i) (a : Transverse i) :
    residualScale (effectiveWeights w) i (actualWeightedResidual_effectivePower w i g) a =
      residualScale w i g a := by
  funext k
  change ((g.val ^ commonWeightGcd w : ℂˣ) : ℂ)^effectiveWeights w k.val * a k =
    ((g.val : ℂˣ) : ℂ)^w k.val * a k
  rw [Units.val_pow_eq_pow_val,← pow_mul,← weight_factor_exact]

/-- The same genuine point stabilizer, restricted along the literal
residual common-divisor power map. -/
def actualWeightedStabilizer_effectivePower (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) :
    actualWeightedAffineStabilizer w i v →* actualWeightedAffineStabilizer (effectiveWeights w) i v where
  toFun g := ⟨actualWeightedResidual_effectivePower w i g.val,
    (actualWeightedAffineStabilizer_mem (effectiveWeights w) i v _).2
      ((actualWeightedResidual_effectivePower_action w i g.val v).trans
        ((actualWeightedAffineStabilizer_mem w i v g.val).1 g.property))⟩
  map_one' := Subtype.ext ((actualWeightedResidual_effectivePower w i).map_one)
  map_mul' g h := Subtype.ext ((actualWeightedResidual_effectivePower w i).map_mul g.val h.val)

theorem actualWeightedStabilizer_effectivePower_unit (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    (actualWeightedStabilizer_effectivePower w i v g).val.val = g.val.val ^ commonWeightGcd w :=
  rfl

theorem actualWeightedStabilizer_effectivePower_surjective (w : Fin n → ℕ) (i : Fin n)
    (hd : 0 < commonWeightGcd w) (v : Transverse i) :
    Surjective (actualWeightedStabilizer_effectivePower w i v) := by
  intro h
  obtain ⟨g,hg⟩ := actualWeightedResidual_effectivePower_surjective w i hd h.val
  have hfix : residualScale w i g v = v := by
    rw [← actualWeightedResidual_effectivePower_action w i g v,hg]
    exact (actualWeightedAffineStabilizer_mem (effectiveWeights w) i v h.val).1 h.property
  exact ⟨⟨g,(actualWeightedAffineStabilizer_mem w i v g).2 hfix⟩,Subtype.ext hg⟩

theorem actualWeightedStabilizerPower_ker_mem (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    g ∈ (actualWeightedStabilizer_effectivePower w i v).ker ↔
      g.val.val ∈ rootsOfUnity (commonWeightGcd w) ℂ := by
  change actualWeightedStabilizer_effectivePower w i v g = 1 ↔
    g.val.val ∈ rootsOfUnity (commonWeightGcd w) ℂ
  rw [mem_rootsOfUnity]
  constructor
  · intro h
    exact congrArg (fun a : actualWeightedAffineStabilizer (effectiveWeights w) i v => a.val.val) h
  · intro h
    exact Subtype.ext (Subtype.ext h)

/-- The kernel itself is precisely the literal complex roots of unity
of order d, with unit unchanged in both directions. -/
def actualWeightedStabilizerPower_kerEquiv (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) :
    (actualWeightedStabilizer_effectivePower w i v).ker ≃* rootsOfUnity (commonWeightGcd w) ℂ where
  toFun h := ⟨h.val.val.val,(actualWeightedStabilizerPower_ker_mem w i v h.val).1 h.property⟩
  invFun h := by
    have hpw := (mem_rootsOfUnity (commonWeightGcd w) h.val).1 h.property
    have hp : h.val ∈ rootsOfUnity (w i) ℂ := by
      apply (mem_rootsOfUnity (w i) h.val).2
      rw [weight_factor_exact w i,pow_mul,hpw,one_pow]
    let g : Residual w i := ⟨h.val,hp⟩
    have hg : actualWeightedResidual_effectivePower w i g = 1 := Subtype.ext hpw
    have hFix : residualScale w i g v = v := by
      rw [← actualWeightedResidual_effectivePower_action w i g v,hg]
      exact (residualAction (effectiveWeights w) i).one_smul v
    let q : actualWeightedAffineStabilizer w i v :=
      ⟨g,(actualWeightedAffineStabilizer_mem w i v g).2 hFix⟩
    exact ⟨q,(actualWeightedStabilizerPower_ker_mem w i v q).2 h.property⟩
  left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem actualWeightedStabilizerPower_kerEquiv_unit (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (h : (actualWeightedStabilizer_effectivePower w i v).ker) :
    (actualWeightedStabilizerPower_kerEquiv w i v h).val = h.val.val.val := rfl

/-- The native quotient-group equivalence of the actual surjection. -/
def actualWeightedStabilizerPower_quotientEquiv (w : Fin n → ℕ) (i : Fin n)
    (hd : 0 < commonWeightGcd w) (v : Transverse i) :
    actualWeightedAffineStabilizer w i v ⧸ (actualWeightedStabilizer_effectivePower w i v).ker ≃*
      actualWeightedAffineStabilizer (effectiveWeights w) i v :=
  QuotientGroup.quotientKerEquivOfSurjective _
    (actualWeightedStabilizer_effectivePower_surjective w i hd v)

theorem actualWeightedStabilizerPower_quotientEquiv_mk (w : Fin n → ℕ) (i : Fin n)
    (hd : 0 < commonWeightGcd w) (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    actualWeightedStabilizerPower_quotientEquiv w i hd v (QuotientGroup.mk g) =
      actualWeightedStabilizer_effectivePower w i v g := rfl

#print axioms actualWeightedResidual_effectivePower_surjective
#print axioms actualWeightedResidual_effectivePower_action
#print axioms actualWeightedStabilizer_effectivePower_unit
#print axioms actualWeightedStabilizer_effectivePower_surjective
#print axioms actualWeightedStabilizerPower_ker_mem
#print axioms actualWeightedStabilizerPower_kerEquiv
#print axioms actualWeightedStabilizerPower_kerEquiv_unit
#print axioms actualWeightedStabilizerPower_quotientEquiv_mk

end CannasHarness.Chapter24ActualWeightedLocalEffectivization

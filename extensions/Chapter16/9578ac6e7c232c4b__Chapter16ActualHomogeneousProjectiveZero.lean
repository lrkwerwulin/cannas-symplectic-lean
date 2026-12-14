import CannasHarness.Chapter16ActualComplexLinearProjectiveAutomorphism
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! The exact usual finite monomial formula, complex projective quotient
and all-pivot dehomogenization. No apparent polynomial is assumed homogeneous:
each monomial actually has the declared total degree. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas Ch16ProjectiveLinearHyperplane
local notation "V" => OrdinaryProjectiveModel
local notation "Q" => ActualOrdinaryProjective

structure ActualHomogeneousPolynomial (n k : ℕ) where
  support : Finset (Fin n → ℕ)
  coeff : (Fin n → ℕ) → ℂ
  degree_eq : ∀ e ∈ support, ∑ j, e j = k

namespace ActualHomogeneousPolynomial

variable {n k : ℕ}

def eval (P : ActualHomogeneousPolynomial n k) (z : V n) : ℂ :=
  ∑ e ∈ P.support, P.coeff e * ∏ j, z j ^ e j

theorem eval_smul (P : ActualHomogeneousPolynomial n k) (a : ℂ) (z : V n) :
    P.eval (a • z) = a^k * P.eval z := by
  simp only [eval,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro e he
  simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,P.degree_eq e he]
  rw [mul_left_comm]

theorem eval_analytic (P : ActualHomogeneousPolynomial n k) :
    ContDiff ℂ ω P.eval := by
  apply ContDiff.sum
  intro e _
  apply contDiff_const.mul
  apply contDiff_prod
  intro j _
  exact (actualProjectiveComplexCoordinate j).contDiff.pow (e j)

end ActualHomogeneousPolynomial

variable {d k : ℕ} (P : ActualHomogeneousPolynomial (d+1) k)

private theorem homogeneousZero_respects (z w : NonzeroVector (d+1))
    (h : letI := complexNonzeroAction (ordinaryWeights (d+1))
         MulAction.orbitRel ℂˣ (NonzeroVector (d+1)) z w) :
    (P.eval z.val = 0) = (P.eval w.val = 0) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : z.val = a.val • w.val := by
    funext j
    have ht := congrFun (congrArg Subtype.val ha) j
    change a.val ^ 1 * w.val j = z.val j at ht
    change z.val j = a.val * w.val j
    simpa only [pow_one] using ht.symm
  apply propext
  rw [he,P.eval_smul]
  exact ⟨fun e => (mul_eq_zero.mp e).resolve_left (pow_ne_zero k (Units.ne_zero a)),
    fun e => by rw [e,mul_zero]⟩

/-- Zero set in the actual ordinary complex projective quotient. -/
def actualHomogeneousProjectiveZero : Set (Q d) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  exact Quotient.lift (fun z => P.eval z.val = 0) (homogeneousZero_respects P)

@[simp] theorem actualHomogeneousProjectiveZero_mk (z : NonzeroVector (d+1)) :
    complexQuotientMk (ordinaryWeights (d+1)) z ∈ actualHomogeneousProjectiveZero P ↔
      P.eval z.val = 0 := Iff.rfl

theorem actualHomogeneousProjectiveZero_closed : IsClosed (actualHomogeneousProjectiveZero P) := by
  have hQ : IsQuotientMap (complexQuotientMk (ordinaryWeights (d+1))) := isQuotientMap_quot_mk
  apply hQ.isCoinducing.isClosed_preimage.mp
  change IsClosed {z : NonzeroVector (d+1) | P.eval z.val = 0}
  exact isClosed_eq (P.eval_analytic.continuous.comp continuous_subtype_val) continuous_const

/-- Affine polynomial at the true pivot: the deleted pivot coordinate is set to one. -/
def actualHomogeneousDehomogenize (i : Fin (d+1)) (z : V d) : ℂ :=
  P.eval (ordinaryProjectiveNormalizedRep i z).val

theorem actualHomogeneousDehomogenize_analytic (i : Fin (d+1)) :
    ContDiff ℂ ω (actualHomogeneousDehomogenize P i) :=
  P.eval_analytic.comp (ordinaryProjectiveNormalizedRep_val_smooth i)

@[simp] theorem actualHomogeneousDehomogenize_inverse_zero_iff (i : Fin (d+1)) (z : V d) :
    (ordinaryStdChart i).symm z ∈ actualHomogeneousProjectiveZero P ↔
      actualHomogeneousDehomogenize P i z = 0 := Iff.rfl

theorem actualHomogeneousDehomogenize_chart_zero_iff (i : Fin (d+1)) (p : Q d)
    (hp : p ∈ (ordinaryStdChart i).source) :
    p ∈ actualHomogeneousProjectiveZero P ↔ actualHomogeneousDehomogenize P i (ordinaryStdChart i p) = 0 := by
  have h := actualHomogeneousDehomogenize_inverse_zero_iff P i (ordinaryStdChart i p)
  rwa [(ordinaryStdChart i).left_inv hp] at h

#print axioms ActualHomogeneousPolynomial.eval_smul
#print axioms ActualHomogeneousPolynomial.eval_analytic
#print axioms actualHomogeneousProjectiveZero_closed
#print axioms actualHomogeneousDehomogenize_analytic
#print axioms actualHomogeneousDehomogenize_chart_zero_iff
end CannasHarness.Ch16RegularProjectiveHypersurface

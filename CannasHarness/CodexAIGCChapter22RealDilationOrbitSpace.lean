import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Real.Lemmas

/-! Cannas da Silva, §22.2, printed p. 135, physical p. 143:b010.
The orbit quotient of the actual real dilation action, with its quotient topology. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Smooth.Ch22Dilation

/-- The additive group of reals acts by (x \mapsto e^t x).
The type synonym only changes additive notation to multiplicative notation. -/
local instance action : MulAction (Multiplicative ℝ) ℝ where
  smul t x := Real.exp t.toAdd * x
  one_smul x := by change Real.exp 0 * x = x; rw [Real.exp_zero, one_mul]
  mul_smul t s x := by
    change Real.exp (t.toAdd + s.toAdd) * x =
      Real.exp t.toAdd * (Real.exp s.toAdd * x)
    rw [Real.exp_add, mul_assoc]

abbrev OrbitSpace := Quotient (MulAction.orbitRel (Multiplicative ℝ) ℝ)

def orbitClass (x : ℝ) : OrbitSpace :=
  Quotient.mk (MulAction.orbitRel (Multiplicative ℝ) ℝ) x

theorem orbitClass_eq_iff (x y : ℝ) :
    orbitClass x = orbitClass y ↔ ∃ t : ℝ, Real.exp t * y = x := by
  constructor
  · intro h
    have hr := Quotient.exact h
    change ∃ t : Multiplicative ℝ, Real.exp t.toAdd * y = x at hr
    obtain ⟨t,ht⟩ := hr
    exact ⟨t.toAdd, ht⟩
  · rintro ⟨t,ht⟩
    apply Quotient.sound
    change ∃ u : Multiplicative ℝ, Real.exp u.toAdd * y = x
    exact ⟨Multiplicative.ofAdd t,ht⟩

theorem orbitClass_eq_positive (x : ℝ) :
    orbitClass x = orbitClass 1 ↔ 0 < x := by
  rw [orbitClass_eq_iff]
  constructor
  · rintro ⟨t,ht⟩
    simpa [← ht] using Real.exp_pos t
  · intro h
    exact ⟨Real.log x, by rw [mul_one, Real.exp_log h]⟩

theorem orbitClass_eq_negative (x : ℝ) :
    orbitClass x = orbitClass (-1) ↔ x < 0 := by
  rw [orbitClass_eq_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact mul_neg_of_pos_of_neg (Real.exp_pos t) (by norm_num)
  · intro h
    exact ⟨Real.log (-x), by rw [Real.exp_log (neg_pos.mpr h), mul_neg_one, neg_neg]⟩

theorem orbitClass_eq_zero (x : ℝ) :
    orbitClass x = orbitClass 0 ↔ x = 0 := by
  rw [orbitClass_eq_iff]
  simp [eq_comm]

/-- The quotient has exactly the three displayed classes. -/
theorem three_orbits :
    (∀ q : OrbitSpace, q = orbitClass 1 ∨ q = orbitClass (-1) ∨ q = orbitClass 0) ∧
      orbitClass 1 ≠ orbitClass (-1) ∧ orbitClass 1 ≠ orbitClass 0 ∧
      orbitClass (-1) ≠ orbitClass 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      obtain h | h | h := lt_trichotomy x 0
      · exact Or.inr (Or.inl ((orbitClass_eq_negative x).mpr h))
      · exact Or.inr (Or.inr ((orbitClass_eq_zero x).mpr h))
      · exact Or.inl ((orbitClass_eq_positive x).mpr h)
  · intro h
    exact (not_lt_of_ge zero_le_one) ((orbitClass_eq_negative 1).mp h)
  · intro h
    exact one_ne_zero ((orbitClass_eq_zero 1).mp h)
  · intro h
    exact neg_ne_zero.mpr one_ne_zero ((orbitClass_eq_zero (-1)).mp h)

theorem projection_continuous : Continuous orbitClass :=
  isQuotientMap_quotient_mk'.continuous

theorem originClass_not_open : ¬ IsOpen ({orbitClass 0} : Set OrbitSpace) := by
  intro h
  have he : orbitClass ⁻¹' {orbitClass 0} = ({0} : Set ℝ) := by
    ext x
    exact orbitClass_eq_zero x
  exact not_isOpen_singleton (0 : ℝ) (he ▸ h.preimage projection_continuous)

theorem orbitSpace_not_Hausdorff : ¬ T2Space OrbitSpace := by
  intro h
  letI := h
  have hc : IsClosed (orbitClass ⁻¹' {orbitClass 1}) :=
    isClosed_singleton.preimage projection_continuous
  have he : orbitClass ⁻¹' {orbitClass 1} = Ioi 0 := by
    ext x
    exact orbitClass_eq_positive x
  have hclosed : IsClosed (Ioi (0 : ℝ)) := he ▸ hc
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by
    rw [closure_Ioi]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  rw [hclosed.closure_eq] at hzero
  exact (lt_irrefl (0 : ℝ)) (show (0 : ℝ) < 0 from hzero)

#print axioms orbitClass_eq_positive
#print axioms orbitClass_eq_negative
#print axioms orbitClass_eq_zero
#print axioms three_orbits
#print axioms originClass_not_open
#print axioms orbitSpace_not_Hausdorff
end CannasHarness.Smooth.Ch22Dilation

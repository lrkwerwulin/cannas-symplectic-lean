import CannasHarness.Chapter27ActualCirclePeriodizationSubgroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Rat.Cast.Lemmas

/-! Actual rational turns of the original integer circles. The
nontriviality test against a finite subgroup is certified by a
literal half-turn after raising to its finite cardinality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch30FiniteCyclicNull
open Ch27ClosedLiftLattice
variable {I : Type*}

def actualRationalLatticeTurn (k : I→ℤ) (q : ℚ) : I→Circle :=
  actualTorusPeriodization ((q:ℝ) • realIntegerLatticePoint k)

/-- In the original fixed stock group, not merely in an abstract
homomorphic image, the actual line agrees with the signed monomial. -/
theorem actual_integer_line_periodization_eq_signed_powers (k : I→ℤ) (r : ℝ) :
    actualTorusPeriodization (r • realIntegerLatticePoint k)=
      fun i => (periodOneCircle r)^(k i) := by
  funext i
  change Circle.exp (2*Real.pi*(r*(k i:ℝ)))=Circle.exp (2*Real.pi*r)^(k i)
  rw [←Circle.exp_intCast_mul]
  congr 1
  ring

theorem actual_rational_lattice_turn_pow_denominator (k : I→ℤ) (q : ℚ) :
    actualRationalLatticeTurn k q ^ q.den=1 := by
  have hDen : (q.den:ℝ)≠0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hNum : (q.den:ℝ)*(q:ℝ)=(q.num:ℝ) := by
    rw [Rat.cast_def,←mul_div_assoc,mul_div_cancel_left₀ _ hDen]
  funext i
  change Circle.exp (2*Real.pi*((q:ℝ)*(k i:ℝ)))^q.den = 1
  rw [←Circle.exp_natCast_mul]
  have he : (q.den:ℝ)*(2*Real.pi*((q:ℝ)*(k i:ℝ)))=
      2*Real.pi*((q.num*k i:ℤ):ℝ) := by
    rw [Int.cast_mul,←hNum]
    ring
  rw [he]
  exact Circle.exp_two_pi_mul_int _

/-- A real nonzero lattice line has an explicit rational turn outside
ANY actual finite subgroup H. In fact its |H|-th power has one
literal half-turn coordinate. -/
theorem actual_integer_line_rational_turn_outside_finite_subgroup
    (H : Subgroup (I→Circle)) (hF : Finite H) (k : I→ℤ) (hk : k≠0) :
    ∃ (j : I) (q : ℚ), k j≠0 ∧
      ((actualRationalLatticeTurn k q)^Nat.card H) j=Circle.exp Real.pi ∧
      actualRationalLatticeTurn k q∉H := by
  letI : Finite H := hF
  obtain ⟨j,hj⟩ : ∃ j : I,k j≠0 := by
    by_contra! h
    exact hk (funext h)
  let m := Nat.card H
  have hm : 0<m := Nat.card_pos
  have hm0 : (m:ℝ)≠0 := Nat.cast_ne_zero.mpr hm.ne'
  have hj0 : (k j:ℝ)≠0 := Int.cast_ne_zero.mpr hj
  let q : ℚ := 1/(2*(m:ℚ)*(k j:ℚ))
  have hq : (q:ℝ)=1/(2*(m:ℝ)*(k j:ℝ)) := by norm_num [q]
  have hp : ((actualRationalLatticeTurn k q)^m) j=Circle.exp Real.pi := by
    change Circle.exp (2*Real.pi*((q:ℝ)*(k j:ℝ)))^m=Circle.exp Real.pi
    rw [←Circle.exp_natCast_mul]
    congr 1
    rw [hq]
    field_simp [hm0,hj0]
  refine ⟨j,q,hj,hp,?_⟩
  intro h
  let a : H := ⟨actualRationalLatticeTurn k q,h⟩
  have ha : a^m=1 := pow_card_eq_one'
  have hg : actualRationalLatticeTurn k q ^ m=1 := congrArg Subtype.val ha
  have he := congrFun hg j
  change (actualRationalLatticeTurn k q ^ m) j=(1:Circle) at he
  exact Circle.exp_pi_ne_one (hp.symm.trans he)

#print axioms actual_integer_line_periodization_eq_signed_powers
#print axioms actual_rational_lattice_turn_pow_denominator
#print axioms actual_integer_line_rational_turn_outside_finite_subgroup
end CannasHarness.Smooth.Ch30FiniteCyclicNull

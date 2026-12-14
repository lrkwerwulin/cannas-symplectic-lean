import CannasHarness.Chapter24EffectiveWeightedProjectivization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt

/-! The actual original and effective weighted circle quotients, and
two distinct orbits on one effective signed level with different
isotropy orders. No orbifold atlas is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology BigOperators

namespace CannasHarness.Chapter24EffectiveWeightedProjectivizationRAW
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization

def literal_orbit_quotient_effective_level
    (n : ℕ) (w : Fin n → ℕ) (h : 0 < Finset.univ.gcd w) (ξ : ℝ) :
    CircleReducedQuotient w ξ ≃ₜ
      CircleReducedQuotient (fun i ↦ w i / (Finset.univ.gcd w))
        (ξ / ((Finset.univ.gcd w : ℕ) : ℝ)) :=
  original_effective_reduced_homeomorphism w h ξ

private def w : Fin 3 → ℕ := ![6,10,14]
private def e : Fin 3 → ℕ := effectiveWeights w
private def a : Fin 3 → ℂ := ![1,0,0]
private def t : ℝ := Real.sqrt (3/8)
private def b : Fin 3 → ℂ := ![(↑t : ℂ),(↑t : ℂ),0]

private theorem hD : commonWeightGcd w = 2 := by
  have hs : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by
    ext i
    fin_cases i <;> decide
  rw [commonWeightGcd,hs,Finset.gcd_insert,Finset.gcd_insert,Finset.gcd_singleton]
  decide

private theorem hw : ∀ i : Fin 3, 0 < w i := by
  intro i
  fin_cases i <;> norm_num [w]

private theorem ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
private theorem htC : (↑t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'

private theorem he0 : e (0 : Fin 3) = 3 := by
  change w 0 / commonWeightGcd w = 3
  rw [hD]
  decide

private theorem he1 : e (1 : Fin 3) = 5 := by
  change w 1 / commonWeightGcd w = 5
  rw [hD]
  decide

private theorem aLevel : momentValue e a = -(3/2 : ℝ) := by
  have h₀ : a (0 : Fin 3) = 1 := rfl
  have h₁ : a (1 : Fin 3) = 0 := rfl
  have h₂ : a (2 : Fin 3) = 0 := rfl
  norm_num [momentValue,Fin.sum_univ_three,he0,h₀,h₁,h₂]

private theorem bLevel : momentValue e b = -(3/2 : ℝ) := by
  have h₀ : b (0 : Fin 3) = (↑t : ℂ) := rfl
  have h₁ : b (1 : Fin 3) = (↑t : ℂ) := rfl
  have h₂ : b (2 : Fin 3) = 0 := rfl
  have hsq : t ^ 2 = (3/8 : ℝ) := Real.sq_sqrt (by norm_num)
  norm_num [momentValue,Fin.sum_univ_three,he0,he1,h₀,h₁,h₂,hsq]

private theorem aGcd : activeWeightGcd w a / commonWeightGcd w = 3 := by
  have hS : activeCoordinates a = ({0} : Finset (Fin 3)) := by
    classical
    ext i
    fin_cases i <;> simp [activeCoordinates,a]
  rw [activeWeightGcd,hS,Finset.gcd_singleton,hD]
  decide

private theorem bGcd : activeWeightGcd w b / commonWeightGcd w = 1 := by
  have hS : activeCoordinates b = ({0,1} : Finset (Fin 3)) := by
    classical
    ext i
    fin_cases i <;> simp [activeCoordinates,b,ht.ne']
  rw [activeWeightGcd,hS,Finset.gcd_insert,Finset.gcd_singleton,hD]
  decide

theorem literal_effective_same_level_distinct_isotropy :
    letI := weightedAction e
    momentValue e a = -(3/2 : ℝ) ∧ momentValue e b = -(3/2 : ℝ) ∧
    Nonempty (Fin 3 ≃ {g : Multiplicative (AddCircle (2*Real.pi)) // g • a = a}) ∧
    Nonempty (Fin 1 ≃ {g : Multiplicative (AddCircle (2*Real.pi)) // g • b = b}) ∧
    (∀ g : Multiplicative (AddCircle (2*Real.pi)), g • a ≠ b) := by
  letI := weightedAction e
  have hd : 0 < commonWeightGcd w := by rw [hD]; norm_num
  have ha : momentValue w a < 0 := by
    rw [original_moment_effective_scaling,hD,show momentValue (effectiveWeights w) a = _ from aLevel]
    norm_num
  have hb : momentValue w b < 0 := by
    rw [original_moment_effective_scaling,hD,show momentValue (effectiveWeights w) b = _ from bLevel]
    norm_num
  have hsA := actual_effective_stabilizer_order w hw hd a ha
  have hsB := actual_effective_stabilizer_order w hw hd b hb
  rw [aGcd] at hsA
  rw [bGcd] at hsB
  refine ⟨aLevel,bLevel,hsA,hsB,?_⟩
  intro g hg
  have he := congrFun hg (1 : Fin 3)
  change circlePhase (e 1 • Multiplicative.toAdd g) * 0 = (↑t : ℂ) at he
  rw [mul_zero] at he
  exact htC he.symm

theorem literal_axis_isotropy_rotates_second_coordinate :
    letI := weightedAction e
    ∃ g : RadianGroup, g ≠ 1 ∧ g • a = a ∧
      circlePhase (e 1 • Multiplicative.toAdd g) ≠ 1 := by
  letI := weightedAction e
  obtain ⟨_,_,⟨fa⟩,⟨fb⟩,_⟩ := literal_effective_same_level_distinct_isotropy
  obtain ⟨g,hg⟩ : ∃ g : {g : RadianGroup // g • a = a}, g.val ≠ 1 := by
    by_contra! h
    have he : fa 0 = fa 1 := Subtype.ext ((h (fa 0)).trans (h (fa 1)).symm)
    exact (by decide : (0 : Fin 3) ≠ 1) (fa.injective he)
  have h₀ : circlePhase (e 0 • Multiplicative.toAdd g.val) = 1 := by
    have he := congrFun g.property (0 : Fin 3)
    change circlePhase (e 0 • Multiplicative.toAdd g.val) * 1 = 1 at he
    rwa [mul_one] at he
  refine ⟨g.val,hg,g.property,?_⟩
  intro h₁
  have hfix : g.val • b = b := by
    funext i
    change circlePhase (e i • Multiplicative.toAdd g.val) * b i = b i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · rw [h₀,one_mul]
    · rw [h₁,one_mul]
    · have h₂ : b (2 : Fin 3) = 0 := rfl
      rw [h₂,mul_zero]
  let u : {h : RadianGroup // h • b = b} := ⟨g.val,hfix⟩
  let v : {h : RadianGroup // h • b = b} := ⟨1,one_smul RadianGroup b⟩
  have huv : u = v := fb.symm.injective (Subsingleton.elim _ _)
  exact hg (congrArg Subtype.val huv)

#print axioms literal_orbit_quotient_effective_level
#print axioms literal_effective_same_level_distinct_isotropy
#print axioms literal_axis_isotropy_rotates_second_coordinate
end CannasHarness.Chapter24EffectiveWeightedProjectivizationRAW

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Literal Young inequality from Homework 15 (6): the genuine dual
value of F at a stable covector, not a supplied supremum bound. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem homework15_young_and_equality {F : V → ℝ} (hF : Continuous F)
    (ℓ : V →L[ℝ] ℝ) (hℓ : Tendsto (fun v : V => F v - ℓ v) (cocompact V) atTop)
    (p : V) :
    ℓ p ≤ F p + sSup (range (fun v : V => ℓ v - F v)) ∧
    (F p + sSup (range (fun v : V => ℓ v - F v)) = ℓ p ↔
      IsMinOn (fun v : V => F v - ℓ v) univ p) := by
  obtain ⟨q,hq⟩ := (hF.sub ℓ.continuous).exists_forall_le hℓ
  have hGreatest : IsGreatest (range (fun v : V => ℓ v - F v)) (ℓ q - F q) := by
    refine ⟨⟨q,rfl⟩,?_⟩
    rintro _ ⟨v,rfl⟩
    have h := hq v
    linarith
  have he := hGreatest.csSup_eq
  rw [he]
  have hqp := hq p
  refine ⟨by linarith,?_⟩
  constructor
  · intro hp v _
    change F p - ℓ p ≤ F v - ℓ v
    have h := hq v
    linarith
  · intro hp
    have h : F p - ℓ p ≤ F q - ℓ q := hp (mem_univ q)
    linarith

theorem homework15_6_actual_young {F : V → ℝ} (hF : Continuous F)
    (ℓ : V →L[ℝ] ℝ) (hℓ : Tendsto (fun v : V => F v - ℓ v) (cocompact V) atTop)
    (p : V) :
    F p + sSup (range (fun v : V => ℓ v - F v)) ≥ ℓ p :=
  (homework15_young_and_equality hF ℓ hℓ p).1

#print axioms homework15_young_and_equality
#print axioms homework15_6_actual_young
end CannasHarness.Legendre.Ch20

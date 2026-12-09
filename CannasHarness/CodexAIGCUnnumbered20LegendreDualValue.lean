import CannasHarness.CodexAIGCUnnumbered20LegendreMinimum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Cannas da Silva §20.2 PDF130:b009: on the stability set the existing
supremum definition of the dual equals the negative attained minimum. -/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff

namespace CannasHarness.Legendre

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- At an actual minimum of the shifted Lagrangian, the existing Legendre
dual (defined by supremum) equals the negative minimum value. -/
theorem dualFunction_eq_neg_of_isMinOn (F : V → ℝ) (ℓ : V →L[ℝ] ℝ) (p : V)
    (hp : IsMinOn (fun x : V ↦ F x - ℓ x) univ p) :
    dualFunction F ℓ = -(F p - ℓ p) := by
  have H : IsGreatest (range (fun x : V ↦ ℓ x - F x)) (ℓ p - F p) := by
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h : F p - ℓ p ≤ F x - ℓ x := hp (mem_univ x)
    linarith
  rw [dualFunction, H.csSup_eq, neg_sub]

/-- On the literal stability set, the shift has a unique attained global
minimum, and the project's dual is its negative value. No diffeomorphism
or book coercivity equivalence is assumed. -/
theorem dualFunction_attained_minimum
    (F : V → ℝ) (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ∈ stabilitySet F) :
    ∃! p : V, IsMinOn (fun x : V ↦ F x - ℓ x) univ p ∧
      dualFunction F ℓ = -(F p - ℓ p) := by
  let f := fun x : V ↦ F x - ℓ x
  have hstable : IsStable f := hℓ
  have hcont : Continuous f := hstable.1.1.continuous
  obtain ⟨p,hp⟩ := hcont.exists_forall_le hstable.2
  have hmin : IsMinOn f univ p := fun q _ ↦ hp q
  refine ⟨p, ⟨hmin, dualFunction_eq_neg_of_isMinOn F ℓ p hmin⟩, ?_⟩
  intro q hq
  by_contra hne
  have hd : fderiv ℝ f p = 0 := (isLocalMinOn_univ_iff.mp hmin.localize).fderiv_eq_zero
  exact (not_lt_of_ge (hq.1 (mem_univ p))) (hessianPositive_strict_minimum f hstable.1 p q hd hne)

/-- Literal equality with the negative infimum of the shifted values;
the previous theorem shows this infimum is an attained minimum. -/
theorem dualFunction_eq_neg_sInf_shift (F : V → ℝ) (ℓ : V →L[ℝ] ℝ)
    (hℓ : ℓ ∈ stabilitySet F) :
    dualFunction F ℓ = -sInf (range (fun x : V ↦ F x - ℓ x)) := by
  obtain ⟨p, ⟨hp, hv⟩, _⟩ := dualFunction_attained_minimum F ℓ hℓ
  have H : IsLeast (range (fun x : V ↦ F x - ℓ x)) (F p - ℓ p) := by
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hp (mem_univ x)
  rw [H.csInf_eq, hv]

/-- When the actual inverse of the Legendre diffeomorphism is supplied,
the dual evaluates by the usual pairing-minus-original formula. -/
theorem dualFunction_eq_at_transformInverse
    (F : V → ℝ) (e : OpenPartialHomeomorph V (V →L[ℝ] ℝ))
    (he : e.target = stabilitySet F) (hmap : ∀ p : V, e p = transform F p)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ∈ stabilitySet F) :
    dualFunction F ℓ = ℓ (e.symm ℓ) - F (e.symm ℓ) := by
  rw [← neg_sub]
  apply dualFunction_eq_neg_of_isMinOn
  exact (transformInverseMinimum F e he hmap ℓ hℓ _).2 rfl

#print axioms dualFunction_eq_neg_of_isMinOn
#print axioms dualFunction_attained_minimum
#print axioms dualFunction_eq_neg_sInf_shift
#print axioms dualFunction_eq_at_transformInverse

end CannasHarness.Legendre

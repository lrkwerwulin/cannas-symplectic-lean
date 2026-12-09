import CannasHarness.Expansion3000.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The canonical quotient pairing of §9.1
Cannas da Silva, physical PDF 59:b004–006. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Linear
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ω : LinearMap.BilinForm ℝ V) (U : Submodule ℝ V)

/-- The printed canonical identification of the literal quotient by the
Lagrangian subspace with its linear dual. -/
def ch09LagrangianQuotientDual
    (hΩ : Function.Bijective Ω) (hU : IsLagrangian Ω U) :
    (V ⧸ U) ≃ₗ[ℝ] Module.Dual ℝ U :=
  (Submodule.quotEquivOfEq U (orthogonal Ω U) hU).trans (quotientOrthogonalEquivDual hΩ U)

/-- The canonical bilinear pairing of the actual quotient and U. -/
def ch09LagrangianQuotientPairing
    (hΩ : Function.Bijective Ω) (hU : IsLagrangian Ω U) :
    (V ⧸ U) →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
  (ch09LagrangianQuotientDual Ω U hΩ hU).toLinearMap

/-- The pairing is independent of representatives and has the printed sign
and order: the quotient vector is the first argument of Ω. -/
theorem ch09LagrangianQuotientPairing_mk
    (hΩ : Function.Bijective Ω) (hU : IsLagrangian Ω U) (v : V) (u : U) :
    ch09LagrangianQuotientPairing Ω U hΩ hU (Submodule.Quotient.mk v) u = Ω v u := by
  change (quotientOrthogonalEquivDual hΩ U
    (Submodule.quotEquivOfEq U (orthogonal Ω U) hU (Submodule.Quotient.mk v))) u = Ω v u
  rw [Submodule.quotEquivOfEq_mk]
  unfold quotientOrthogonalEquivDual
  rw [LinearEquiv.trans_apply]
  let e := Submodule.quotEquivOfEq (LinearMap.ker (restrictedFlat Ω U)) (orthogonal Ω U)
    (ker_restrictedFlat U)
  have he : e.symm (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (Submodule.quotEquivOfEq_mk _ _ (ker_restrictedFlat U) v).symm
  rw [he, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- Neither radical of the actual canonical pairing contains a nonzero vector. -/
theorem ch09LagrangianQuotientPairing_nondegenerate
    (hΩ : Function.Bijective Ω) (hU : IsLagrangian Ω U) :
    (∀ x : V ⧸ U, (∀ u : U, ch09LagrangianQuotientPairing Ω U hΩ hU x u = 0) → x = 0) ∧
      (∀ u : U, (∀ x : V ⧸ U, ch09LagrangianQuotientPairing Ω U hΩ hU x u = 0) → u = 0) := by
  let D := ch09LagrangianQuotientDual Ω U hΩ hU
  constructor
  · intro x hx
    apply D.injective
    rw [map_zero]
    ext u
    exact hx u
  · intro u hu
    apply (Module.forall_dual_apply_eq_zero_iff ℝ u).mp
    intro L
    obtain ⟨x,rfl⟩ := D.surjective L
    exact hu x

/-- A bilinear pairing with the printed formula is uniquely determined. -/
theorem ch09LagrangianQuotientPairing_unique
    (hΩ : Function.Bijective Ω) (hU : IsLagrangian Ω U)
    (P : (V ⧸ U) →ₗ[ℝ] U →ₗ[ℝ] ℝ)
    (hP : ∀ (v : V) (u : U), P (Submodule.Quotient.mk v) u = Ω v u) :
    P = ch09LagrangianQuotientPairing Ω U hΩ hU := by
  apply LinearMap.ext
  intro p
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective U p
  apply LinearMap.ext
  intro u
  rw [hP, ch09LagrangianQuotientPairing_mk]


/-- The source claim with the standard finite-dimensional nondegeneracy
hypothesis, including its defining representative formula. -/
theorem ch09CanonicalLagrangianQuotientPairing [FiniteDimensional ℝ V]
    (hΩ : Ω.Nondegenerate) (hU : IsLagrangian Ω U) :
    ∃! P : (V ⧸ U) →ₗ[ℝ] U →ₗ[ℝ] ℝ,
      (∀ (v : V) (u : U), P (Submodule.Quotient.mk v) u = Ω v u) ∧
      (∀ x : V ⧸ U, (∀ u : U, P x u = 0) → x = 0) ∧
      (∀ u : U, (∀ x : V ⧸ U, P x u = 0) → u = 0) := by
  have hi : Function.Injective Ω := LinearMap.ker_eq_bot.mp hΩ.ker_eq_bot
  have hbij : Function.Bijective Ω :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hi⟩
  exact ⟨ch09LagrangianQuotientPairing Ω U hbij hU,
    ⟨ch09LagrangianQuotientPairing_mk Ω U hbij hU,
      ch09LagrangianQuotientPairing_nondegenerate Ω U hbij hU⟩,
    fun Q hQ ↦ ch09LagrangianQuotientPairing_unique Ω U hbij hU Q hQ.1⟩

#print axioms ch09CanonicalLagrangianQuotientPairing
#print axioms ch09LagrangianQuotientDual
#print axioms ch09LagrangianQuotientPairing
#print axioms ch09LagrangianQuotientPairing_mk
#print axioms ch09LagrangianQuotientPairing_nondegenerate
#print axioms ch09LagrangianQuotientPairing_unique
end CannasHarness.Linear

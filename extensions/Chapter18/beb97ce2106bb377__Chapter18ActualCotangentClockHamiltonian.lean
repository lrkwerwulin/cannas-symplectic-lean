import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The actual cotangent-coordinate calculation for the exercise in
Cannas §18.1. The clock jet is proved separately. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ContinuousLinearMap Module

namespace CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Fiber (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] ℝ
abbrev Phase (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × Fiber E

/-- The original tautological covector in the actual cotangent chart. -/
def bookTautological (z : Phase E) : Fiber (Phase E) :=
  z.2.comp (fst ℝ E (Fiber E))

/-- The author uses negative exterior derivative of the tautological form. -/
def bookCanonical (u v : Phase E) : ℝ := v.2 u.1 - u.2 v.1

theorem bookTautological_apply (z u : Phase E) : bookTautological z u = z.2 u.1 := rfl

theorem bookCanonical_eq_negative_exterior (z u v : Phase E) :
    bookCanonical u v =
      fderiv ℝ (bookTautological (E := E)) z v u -
        fderiv ℝ (bookTautological (E := E)) z u v := by
  let P := fst ℝ E (Fiber E)
  have h := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_comp (hasFDerivAt_const P z)
  have he : fderiv ℝ (bookTautological (E := E)) z =
      (compL ℝ (Phase E) E ℝ).flip P ∘L snd ℝ E (Fiber E) := by
    change fderiv ℝ (fun y : Phase E => y.2.comp P) z =
      (compL ℝ (Phase E) E ℝ).flip P ∘L snd ℝ E (Fiber E)
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using h.fderiv
  rw [he]
  rfl

theorem bookCanonical_left_nondegenerate [FiniteDimensional ℝ E] {u : Phase E}
    (h : ∀ v : Phase E, bookCanonical u v = 0) : u = 0 := by
  let B := Module.finBasis ℝ E
  have h₀ : u.1 = 0 := by
    apply B.repr.injective
    ext i
    have hz := h (0, LinearMap.toContinuousLinearMap (B.coord i))
    simpa [bookCanonical, Basis.coord_apply] using hz
  have h₁ : u.2 = 0 := by
    ext v
    have hz := h (v,0)
    simpa [bookCanonical] using hz
  exact Prod.ext h₀ h₁

/-- The prescribed exercise Hamiltonian, evaluated at the same cotangent
vector and the original base field. -/
def bookLiftHamiltonian (X : E → E) (z : Phase E) : ℝ := z.2 (X z.1)

/-- This formula is derived from the true clock lift in the companion file. -/
def bookLiftVector (X : E → E) (z : Phase E) : Phase E :=
  (X z.1, -z.2.comp (fderiv ℝ X z.1))

theorem bookLiftHamiltonian_fderiv_apply {X : E → E} {z : Phase E}
    (hX : DifferentiableAt ℝ X z.1) (u : Phase E) :
    fderiv ℝ (bookLiftHamiltonian X) z u =
      z.2 (fderiv ℝ X z.1 u.1) + u.2 (X z.1) := by
  have hx := hX.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ))
  have hh := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_apply hx
  rw [show fderiv ℝ (bookLiftHamiltonian X) z = _ from hh.fderiv]
  rfl

theorem bookLiftVector_actual_hamiltonian {X : E → E} {z : Phase E}
    (hX : DifferentiableAt ℝ X z.1) (u : Phase E) :
    bookCanonical (bookLiftVector X z) u = fderiv ℝ (bookLiftHamiltonian X) z u := by
  rw [bookLiftHamiltonian_fderiv_apply hX]
  simp [bookCanonical, bookLiftVector, sub_neg_eq_add, add_comm]

theorem bookLiftHamiltonian_eq_tautological (X : E → E) (z : Phase E) :
    bookLiftHamiltonian X z = bookTautological z (bookLiftVector X z) := rfl

theorem bookLiftVector_unique [FiniteDimensional ℝ E] {X : E → E} {z Y : Phase E}
    (hX : DifferentiableAt ℝ X z.1)
    (hY : ∀ u : Phase E, bookCanonical Y u = fderiv ℝ (bookLiftHamiltonian X) z u) :
    Y = bookLiftVector X z := by
  apply sub_eq_zero.mp
  apply bookCanonical_left_nondegenerate
  intro u
  have h := (hY u).trans (bookLiftVector_actual_hamiltonian hX u).symm
  have he (a b : Phase E) : bookCanonical (a - b) u =
      bookCanonical a u - bookCanonical b u := by
    simp [bookCanonical, sub_sub_sub_comm]
  rw [he, h, sub_self]

#print axioms bookCanonical_eq_negative_exterior
#print axioms bookCanonical_left_nondegenerate
#print axioms bookLiftHamiltonian_fderiv_apply
#print axioms bookLiftVector_actual_hamiltonian
#print axioms bookLiftHamiltonian_eq_tautological
#print axioms bookLiftVector_unique
end CannasHarness.Smooth.Ch18ActualCotangentLift

import CannasHarness.CodexAIGCChapter30NativeCartanPointForms
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Homework 23(2a): degreewise cohomology of the actual Cartan
model on the point. All geometric positive degrees vanish. The
polynomial variable has degree two, the Cartan operator is zero,
and the cohomology quotient is formed explicitly. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section

open scoped Polynomial TensorProduct
open Set Polynomial
open CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPoint

def pointCartanWeight (n : ℕ) : Submodule ℂ (Polynomial ℂ) where
  carrier := {p | ∀ k : ℕ, 2*k ≠ n → p.coeff k = 0}
  zero_mem' k _ := Polynomial.coeff_zero k
  add_mem' {p q} hp hq k hk := by
    rw [Polynomial.coeff_add,hp k hk,hq k hk,zero_add]
  smul_mem' c p hp k hk := by
    rw [Polynomial.coeff_smul,hp k hk,smul_zero]

theorem pointCartanWeight_monomial (k : ℕ) (z : ℂ) :
    Polynomial.monomial k z ∈ pointCartanWeight (2*k) := by
  intro l hl
  apply Polynomial.coeff_monomial_of_ne
  intro e
  exact hl (e ▸ rfl)

theorem pointCartan_X_has_degree_two :
    (Polynomial.X : Polynomial ℂ) ∈ pointCartanWeight 2 := by
  exact pointCartanWeight_monomial 1 1

/-- Multiplication in the literal polynomial algebra obeys the
Cartan total grading, with no artificial degree-one generator. -/
theorem pointCartanWeight_mul (n m : ℕ) (p q : Polynomial ℂ)
    (hp : p ∈ pointCartanWeight n) (hq : q ∈ pointCartanWeight m) :
    p*q ∈ pointCartanWeight (n+m) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro a ha
  have e : a.1+a.2 = k := Finset.mem_antidiagonal.mp ha
  by_cases h₁ : 2*a.1 = n
  · have h₂ : 2*a.2 ≠ m := by omega
    rw [hq a.2 h₂,mul_zero]
  · rw [hp a.1 h₁,zero_mul]

/-- The Cartan differential on this collapsed real-form tensor
model is the zero map: both the geometric d and insertion terms
were separately proved to vanish on the actual point. -/
def pointCartanDifferential (n : ℕ) : pointCartanWeight n →ₗ[ℂ] pointCartanWeight (n+1) := 0

theorem pointCartan_diff_tmul_exterior (α : PointForm 0) (p : Polynomial ℂ) :
    (Form.exteriorDerivative α ⊗ₜ[ℝ] p : PointForm 1 ⊗[ℝ] Polynomial ℂ) = 0 := by
  rw [pointExteriorDerivative_zero,TensorProduct.zero_tmul]

theorem pointCartanDiff_squared (n : ℕ) :
    (pointCartanDifferential (n+1)).comp (pointCartanDifferential n) = 0 := rfl

def pointCartanCycles (n : ℕ) : Submodule ℂ (pointCartanWeight n) :=
  LinearMap.ker (pointCartanDifferential n)

theorem pointCartanCycles_eq_top (n : ℕ) : pointCartanCycles n = ⊤ := by
  simp [pointCartanCycles,pointCartanDifferential]

def pointCartanBoundaries (n : ℕ) : Submodule ℂ (pointCartanCycles n) := ⊥

def pointCartanBoundaryMap (n : ℕ) : pointCartanWeight n →ₗ[ℂ] pointCartanCycles (n+1) :=
  (pointCartanDifferential n).codRestrict (pointCartanCycles (n+1)) (fun p ↦ by
    simp [pointCartanCycles,pointCartanDifferential])

theorem pointCartanBoundaries_range (n : ℕ) :
    LinearMap.range (pointCartanBoundaryMap n) = pointCartanBoundaries (n+1) := by
  have h : pointCartanBoundaryMap n = 0 := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    rfl
  rw [h,LinearMap.range_zero]
  rfl

/-- All cochains were proved to be cycles. Use that identification
to form the cohomology quotient directly in the cochain model. -/
def pointCartanCochainBoundaries (n : ℕ) : Submodule ℂ (pointCartanWeight n) := ⊥

theorem pointCartanCochainBoundaries_range (n : ℕ) :
    LinearMap.range (pointCartanDifferential n) = pointCartanCochainBoundaries (n+1) := by
  simp [pointCartanDifferential,pointCartanCochainBoundaries]

abbrev PointCartanH (n : ℕ) :=
  @HasQuotient.Quotient (↑(pointCartanWeight n) : Type) (Submodule ℂ (pointCartanWeight n))
    (Submodule.hasQuotient (R := ℂ) (M := (pointCartanWeight n))) (pointCartanCochainBoundaries n)

/-- Actual quotient by the checked zero boundaries, identified
with the correspondingly graded polynomial cochains. -/
def pointCartanHEquivWeight (n : ℕ) : PointCartanH n ≃ₗ[ℂ] pointCartanWeight n :=
  Submodule.quotEquivOfEqBot (R := ℂ) (M := (pointCartanWeight n))
    (pointCartanCochainBoundaries n) rfl

def pointCartanWeight_even_equiv (k : ℕ) : pointCartanWeight (2*k) ≃ₗ[ℂ] ℂ where
  toFun p := p.val.coeff k
  invFun z := ⟨Polynomial.monomial k z,pointCartanWeight_monomial k z⟩
  left_inv p := by
    apply Subtype.ext
    apply Polynomial.ext
    intro j
    change (Polynomial.monomial k (p.val.coeff k)).coeff j = p.val.coeff j
    by_cases h : k = j
    · subst j
      rw [Polynomial.coeff_monomial_same]
    · rw [Polynomial.coeff_monomial_of_ne _ (Ne.symm h)]
      exact (p.property j (by omega)).symm
  right_inv z := Polynomial.coeff_monomial_same k z
  map_add' p q := Polynomial.coeff_add p.val q.val k
  map_smul' c p := Polynomial.coeff_smul c p.val k

theorem pointCartanWeight_odd_eq_zero (k : ℕ) (p : pointCartanWeight (2*k+1)) : p = 0 := by
  apply Subtype.ext
  apply Polynomial.ext
  intro j
  change p.val.coeff j = (0 : Polynomial ℂ).coeff j
  rw [Polynomial.coeff_zero]
  exact p.property j (by omega)

/-- The even cohomology in degree 2k is one copy of ℂ, via the
coefficient of the actual polynomial monomial X^k. -/
def pointCartanH_even_equiv (k : ℕ) : PointCartanH (2*k) ≃ₗ[ℂ] ℂ :=
  (pointCartanHEquivWeight (2*k)).trans (pointCartanWeight_even_equiv k)

/-- The odd cohomology is genuinely zero. -/
theorem pointCartanH_odd_eq_zero (k : ℕ) (x : PointCartanH (2*k+1)) : x = 0 := by
  apply (pointCartanHEquivWeight (2*k+1)).injective
  rw [map_zero]
  exact pointCartanWeight_odd_eq_zero k _

end CannasHarness.Smooth.Ch30CartanPoint

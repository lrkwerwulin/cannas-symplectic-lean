import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel

/-! Homework 23(2c), algebraic curvature substitution on actual finite
polynomial cochains. The scalar variable is represented by its exponent. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {R A B : Type*} [Semiring R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Finite polynomials with coefficients in a module, not assumed a ring. -/
abbrev PolyCoeff (A : Type*) [Zero A] := ℕ →₀ A

def monomialL (n : ℕ) : A →ₗ[R] PolyCoeff A := Finsupp.lsingle n

def coeffMap (f : A →ₗ[R] B) : PolyCoeff A →ₗ[R] PolyCoeff B :=
  Finsupp.lsum ℕ (fun n => (monomialL (R := R) n).comp f)

def mulXL : PolyCoeff A →ₗ[R] PolyCoeff A :=
  Finsupp.lsum ℕ (fun n => monomialL (R := R) (n + 1))

@[simp] theorem coeffMap_mono (f : A →ₗ[R] B) (n : ℕ) (a : A) :
    coeffMap f (Finsupp.single n a) = Finsupp.single n (f a) := by
  simp [coeffMap, monomialL]

@[simp] theorem mulXL_mono (n : ℕ) (a : A) :
    mulXL (R := R) (Finsupp.single n a) = Finsupp.single (n + 1) a := by
  simp [mulXL, monomialL]

def curvaturePower (F : A →ₗ[R] A) : ℕ → A →ₗ[R] A
  | 0 => LinearMap.id
  | n + 1 => (curvaturePower F n).comp F

def substitute (F : A →ₗ[R] A) : PolyCoeff A →ₗ[R] A :=
  Finsupp.lsum ℕ (curvaturePower F)

@[simp] theorem substitute_mono (F : A →ₗ[R] A) (n : ℕ) (a : A) :
    substitute F (Finsupp.single n a) = curvaturePower F n a := by
  simp [substitute]

/-- The exponent-by-exponent divided difference at the curvature. -/
def divMonomial (F : A →ₗ[R] A) : ℕ → A →ₗ[R] PolyCoeff A
  | 0 => 0
  | n + 1 => monomialL n + (divMonomial F n).comp F

def divideXSub (F : A →ₗ[R] A) : PolyCoeff A →ₗ[R] PolyCoeff A :=
  Finsupp.lsum ℕ (divMonomial F)

@[simp] theorem divideXSub_mono (F : A →ₗ[R] A) (n : ℕ) (a : A) :
    divideXSub F (Finsupp.single n a) = divMonomial F n a := by
  simp [divideXSub]

/-- The actual operator X−F on coefficient polynomials. -/
def xSubCurvature (F : A →ₗ[R] A) : PolyCoeff A →ₗ[R] PolyCoeff A :=
  mulXL - coeffMap F

theorem xSubCurvature_mono (F : A →ₗ[R] A) (n : ℕ) (a : A) :
    xSubCurvature F (Finsupp.single n a) =
      Finsupp.single (n+1) a - Finsupp.single n (F a) := by
  simp [xSubCurvature]

theorem divide_monic_left (F : A →ₗ[R] A) (p : PolyCoeff A) :
    divideXSub F (xSubCurvature F p) = p := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp [hf, hg]
  · intro n a
    rw [xSubCurvature_mono, map_sub, divideXSub_mono, divideXSub_mono]
    change Finsupp.single n a + divMonomial F n (F a) - divMonomial F n (F a) = _
    simp

theorem monic_divide_mono (F : A →ₗ[R] A) (n : ℕ) (a : A) :
    xSubCurvature F (divMonomial F n a) =
      Finsupp.single n a - Finsupp.single 0 (curvaturePower F n a) := by
  induction n generalizing a with
  | zero => simp [divMonomial, curvaturePower]
  | succ n ih =>
    change xSubCurvature F (Finsupp.single n a + divMonomial F n (F a)) =
      Finsupp.single (n+1) a - Finsupp.single 0 (curvaturePower F n (F a))
    rw [map_add, xSubCurvature_mono, ih]
    abel

theorem monic_divide_right (F : A →ₗ[R] A) (p : PolyCoeff A) :
    xSubCurvature F (divideXSub F p) = p - Finsupp.single 0 (substitute F p) := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro f g hf hg
    simp only [map_add, hf, hg, Finsupp.single_add]
    abel
  · intro n a; rw [divideXSub_mono, substitute_mono]; exact monic_divide_mono F n a

theorem substitute_xSub (F : A →ₗ[R] A) (p : PolyCoeff A) :
    substitute F (xSubCurvature F p) = 0 := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro f g hf hg; simp [hf, hg]
  · intro n a; rw [xSubCurvature_mono, map_sub, substitute_mono, substitute_mono]
    change curvaturePower F n (F a) - curvaturePower F n (F a) = 0
    simp

theorem substitute_const (F : A →ₗ[R] A) (a : A) :
    substitute F (Finsupp.single 0 a) = a := by simp [curvaturePower]

theorem divide_const (F : A →ₗ[R] A) (a : A) :
    divideXSub F (Finsupp.single 0 a) = 0 := by simp [divMonomial]

theorem coeffMap_commutes_xSub (f : A →ₗ[R] B) (F : A →ₗ[R] A) (G : B →ₗ[R] B)
    (h : ∀ a, f (F a) = G (f a)) (p : PolyCoeff A) :
    coeffMap f (xSubCurvature F p) = xSubCurvature G (coeffMap f p) := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro n a
    simp [xSubCurvature_mono, h]

theorem commute_curvaturePower (f : A →ₗ[R] B) (F : A →ₗ[R] A) (G : B →ₗ[R] B)
    (h : ∀ a, f (F a) = G (f a)) (n : ℕ) (a : A) :
    f (curvaturePower F n a) = curvaturePower G n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change f (curvaturePower F n (F a)) = curvaturePower G n (G (f a))
    rw [ih, h]

theorem substitute_commutes (f : A →ₗ[R] B) (F : A →ₗ[R] A) (G : B →ₗ[R] B)
    (h : ∀ a, f (F a) = G (f a)) (p : PolyCoeff A) :
    f (substitute F p) = substitute G (coeffMap f p) := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro n a; simp [commute_curvaturePower f F G h]

theorem divide_commutes_mono (f : A →ₗ[R] B) (F : A →ₗ[R] A) (G : B →ₗ[R] B)
    (h : ∀ a, f (F a) = G (f a)) (n : ℕ) (a : A) :
    coeffMap f (divMonomial F n a) = divMonomial G n (f a) := by
  induction n generalizing a with
  | zero => simp [divMonomial]
  | succ n ih =>
    change coeffMap f (Finsupp.single n a + divMonomial F n (F a)) =
      Finsupp.single n (f a) + divMonomial G n (G (f a))
    rw [map_add, coeffMap_mono, ih, h]

theorem divide_commutes (f : A →ₗ[R] B) (F : A →ₗ[R] A) (G : B →ₗ[R] B)
    (h : ∀ a, f (F a) = G (f a)) (p : PolyCoeff A) :
    coeffMap f (divideXSub F p) = divideXSub G (coeffMap f p) := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro n a; simp [divide_commutes_mono f F G h]

end CannasHarness.Smooth.Ch30CartanPrincipal

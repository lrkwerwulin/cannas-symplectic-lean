import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Actual complex alternating two-forms and their mixed pairing

This uses stock alternating maps on two honest vector arguments; it does not
identify them with a merely formal eigenvalue label for an insertion action.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

namespace CannasHarness.Chapter14ActualComplexification
noncomputable section

variable {W P N : Type*} [AddCommGroup W] [Module ℂ W]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup N] [Module ℂ N]

abbrev ActualAltTwo (W : Type*) [AddCommGroup W] [Module ℂ W] :=
  W [⋀^Fin 2]→ₗ[ℂ] ℂ

abbrev ActualMixedPairing (P N : Type*) [AddCommGroup P] [Module ℂ P]
    [AddCommGroup N] [Module ℂ N] := P →ₗ[ℂ] N →ₗ[ℂ] ℂ

def altTwoArgs {F : Type*} (x y : F) : Fin 2 → F := ![x,y]

@[simp] theorem altTwoArgs_zero {F : Type*} (x y : F) : altTwoArgs x y 0 = x := rfl
@[simp] theorem altTwoArgs_one {F : Type*} (x y : F) : altTwoArgs x y 1 = y := rfl

theorem altTwoArgs_eta {F : Type*} (a : Fin 2 → F) : altTwoArgs (a 0) (a 1) = a := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem altTwoArgs_update_zero {F : Type*} (a : Fin 2 → F) (x : F) :
    Function.update a 0 x = altTwoArgs x (a 1) := by
  funext i
  fin_cases i <;> simp

@[simp] theorem altTwoArgs_update_one {F : Type*} (a : Fin 2 → F) (y : F) :
    Function.update a 1 y = altTwoArgs (a 0) y := by
  funext i
  fin_cases i <;> simp

abbrev altTwoEval (f : ActualAltTwo W) (x y : W) : ℂ := f (altTwoArgs x y)

theorem altTwo_ext {f g : ActualAltTwo W} (h : ∀ x y, altTwoEval f x y = altTwoEval g x y) :
    f = g := by
  ext a
  exact (show f a = g a by simpa only [altTwoEval, altTwoArgs_eta] using h (a 0) (a 1))

def altTwoPair (f : ActualAltTwo W) : ActualMixedPairing W W where
  toFun x :=
    { toFun := fun y => altTwoEval f x y
      map_add' := fun y z => by
        simpa only [altTwoArgs_update_one, altTwoArgs_zero]
          using f.map_update_add (altTwoArgs x y) 1 y z
      map_smul' := fun c y => by
        change f (altTwoArgs x (c • y)) = c • f (altTwoArgs x y)
        simpa only [altTwoArgs_update_one, altTwoArgs_zero]
          using f.map_update_smul (altTwoArgs x y) 1 c y }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change f (altTwoArgs (x+y) z) = f (altTwoArgs x z) + f (altTwoArgs y z)
    simpa only [altTwoArgs_update_zero, altTwoArgs_one]
      using f.map_update_add (altTwoArgs x z) 0 x y
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change f (altTwoArgs (c • x) z) = c • f (altTwoArgs x z)
    simpa only [altTwoArgs_update_zero, altTwoArgs_one]
      using f.map_update_smul (altTwoArgs x z) 0 c x

theorem altTwoPair_apply (f : ActualAltTwo W) (x y : W) :
    altTwoPair f x y = altTwoEval f x y := rfl

theorem altTwo_eval_add_left (f : ActualAltTwo W) (x y z : W) :
    altTwoEval f (x+y) z = altTwoEval f x z + altTwoEval f y z := by
  change altTwoPair f (x+y) z = altTwoPair f x z + altTwoPair f y z
  rw [map_add, LinearMap.add_apply]

theorem altTwo_eval_add_right (f : ActualAltTwo W) (x y z : W) :
    altTwoEval f x (y+z) = altTwoEval f x y + altTwoEval f x z :=
  map_add (altTwoPair f x) y z

theorem altTwo_eval_smul_left (f : ActualAltTwo W) (c : ℂ) (x y : W) :
    altTwoEval f (c • x) y = c * altTwoEval f x y := by
  change altTwoPair f (c • x) y = c * altTwoPair f x y
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem altTwo_eval_smul_right (f : ActualAltTwo W) (c : ℂ) (x y : W) :
    altTwoEval f x (c • y) = c * altTwoEval f x y :=
  map_smul (altTwoPair f x) c y

@[simp] theorem altTwo_eval_zero_left (f : ActualAltTwo W) (y : W) : altTwoEval f 0 y = 0 := by
  change altTwoPair f 0 y = 0
  rw [map_zero, LinearMap.zero_apply]

@[simp] theorem altTwo_eval_zero_right (f : ActualAltTwo W) (x : W) : altTwoEval f x 0 = 0 :=
  map_zero (altTwoPair f x)

theorem altTwo_eval_diag (f : ActualAltTwo W) (x : W) : altTwoEval f x x = 0 :=
  f.map_eq_zero_of_eq (altTwoArgs x x) (i := 0) (j := 1) rfl (by decide)

theorem altTwo_eval_swap (f : ActualAltTwo W) (x y : W) :
    altTwoEval f y x = -altTwoEval f x y := by
  have h := altTwo_eval_diag f (x+y)
  rw [altTwo_eval_add_left, altTwo_eval_add_right, altTwo_eval_add_right,
    altTwo_eval_diag, altTwo_eval_diag, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (add_comm (altTwoEval f y x) _ ▸ h)

def altTwoOfPair (B : ActualMixedPairing W W) (h : ∀ x, B x x = 0) : ActualAltTwo W where
  toFun a := B (a 0) (a 1)
  map_update_add' a i x y := by
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl <;> simp
  map_update_smul' a i c x := by
    have hi : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with rfl | rfl <;> simp
  map_eq_zero_of_eq' a i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact hij ▸ h (a 1)
    · exact hij ▸ h (a 0)
    · exact (hne rfl).elim

theorem altTwo_of_pair_eval (b : ActualMixedPairing W W) (h : ∀ x, b x x = 0) (x y : W) :
    altTwoEval (altTwoOfPair b h) x y = b x y := rfl

def mixedPull (p : W →ₗ[ℂ] P) (n : W →ₗ[ℂ] N) (b : ActualMixedPairing P N) :
    ActualMixedPairing W W where
  toFun x := (b (p x)).comp n
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem mixedPull_apply (p : W →ₗ[ℂ] P) (n : W →ₗ[ℂ] N) (b : ActualMixedPairing P N)
    (x y : W) : mixedPull p n b x y = b (p x) (n y) := rfl

def mixedTranspose (b : ActualMixedPairing W W) : ActualMixedPairing W W :=
  LinearMap.flip b

theorem mixedTranspose_apply (b : ActualMixedPairing W W) (x y : W) :
    mixedTranspose b x y = b y x := rfl

def altTwoMixedExtension (p : W →ₗ[ℂ] P) (n : W →ₗ[ℂ] N) (b : ActualMixedPairing P N) :
    ActualAltTwo W :=
  let q := mixedPull p n b
  altTwoOfPair (q - mixedTranspose q) (fun x => sub_self (q x x))

theorem altTwo_mixed_extension_eval (p : W →ₗ[ℂ] P) (n : W →ₗ[ℂ] N)
    (b : ActualMixedPairing P N) (x y : W) :
    altTwoEval (altTwoMixedExtension p n b) x y = b (p x) (n y) - b (p y) (n x) := rfl

def altTwoMixedRestrict (p : P →ₗ[ℂ] W) (n : N →ₗ[ℂ] W)
    (f : ActualAltTwo W) : ActualMixedPairing P N where
  toFun x := (altTwoPair f (p x)).comp n
  map_add' x y := by ext z; simp
  map_smul' c x := by ext z; simp

theorem altTwo_mixed_restrict_eval (p : P →ₗ[ℂ] W) (n : N →ₗ[ℂ] W)
    (f : ActualAltTwo W) (x : P) (y : N) :
    altTwoMixedRestrict p n f x y = altTwoEval f (p x) (n y) := rfl

theorem altTwo_comp_eval (f : ActualAltTwo P) (p : W →ₗ[ℂ] P) (x y : W) :
    altTwoEval (f.compLinearMap p) x y = altTwoEval f (p x) (p y) := by
  change f (p ∘ altTwoArgs x y) = f (altTwoArgs (p x) (p y))
  congr 1
  funext i
  fin_cases i <;> rfl

def altTwoCovectorWedge (f g : W →ₗ[ℂ] ℂ) : ActualAltTwo W :=
  altTwoMixedExtension LinearMap.id LinearMap.id (f.smulRight g)

theorem altTwo_covector_wedge_eval (f g : W →ₗ[ℂ] ℂ) (x y : W) :
    altTwoEval (altTwoCovectorWedge f g) x y = f x * g y - f y * g x := rfl

#print axioms altTwoArgs_eta
#print axioms altTwo_ext
#print axioms altTwoPair
#print axioms altTwo_eval_add_left
#print axioms altTwo_eval_add_right
#print axioms altTwo_eval_smul_left
#print axioms altTwo_eval_smul_right
#print axioms altTwo_eval_diag
#print axioms altTwo_eval_swap
#print axioms altTwoOfPair
#print axioms mixedPull
#print axioms mixedTranspose
#print axioms altTwoMixedExtension
#print axioms altTwo_mixed_extension_eval
#print axioms altTwoMixedRestrict
#print axioms altTwo_mixed_restrict_eval
#print axioms altTwo_comp_eval
#print axioms altTwoCovectorWedge
#print axioms altTwo_covector_wedge_eval

end
end CannasHarness.Chapter14ActualComplexification

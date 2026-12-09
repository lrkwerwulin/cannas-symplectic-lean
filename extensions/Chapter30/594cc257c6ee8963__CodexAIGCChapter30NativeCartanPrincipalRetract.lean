import CannasHarness.CodexAIGCChapter30NativeCartanPrincipalDivision
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Homework 23(2c), the exact deformation retraction of the split
Cartan differential. This algebraic result is independent of descent data. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {R A V J : Type*} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] [AddCommGroup J] [Module R J]

abbrev SplitCartan (A : Type*) [Zero A] := PolyCoeff A × PolyCoeff A

/-- In pair coordinates, `D(a,b)=(d a+(F−X)b,−d b)`. -/
def splitD (d F : A →ₗ[R] A) : SplitCartan A →ₗ[R] SplitCartan A :=
  let l := LinearMap.fst R (PolyCoeff A) (PolyCoeff A)
  let r := LinearMap.snd R (PolyCoeff A) (PolyCoeff A)
  ((coeffMap d).comp l - (xSubCurvature F).comp r).prod (-(coeffMap d).comp r)

theorem splitD_apply (d F : A →ₗ[R] A) (a b : PolyCoeff A) :
    splitD d F (a,b) = (coeffMap d a - xSubCurvature F b, -coeffMap d b) := rfl

theorem coeffMap_square (d : A →ₗ[R] A) (h : ∀ a, d (d a) = 0) (p : PolyCoeff A) :
    coeffMap d (coeffMap d p) = 0 := by
  refine Finsupp.induction_linear p ?_ ?_ ?_
  · simp
  · intro a b ha hb; simp [ha, hb]
  · intro n a; simp [h]

theorem splitD_squared (d F : A →ₗ[R] A) (hd : ∀ a, d (d a) = 0)
    (h : ∀ a, d (F a) = F (d a)) (p : SplitCartan A) :
    splitD d F (splitD d F p) = 0 := by
  rcases p with ⟨a,b⟩
  simp [splitD_apply, coeffMap_square d hd,
    coeffMap_commutes_xSub d F F h]

def splitIncl : A →ₗ[R] SplitCartan A := (monomialL 0).prod 0

def splitEval (F : A →ₗ[R] A) : SplitCartan A →ₗ[R] A :=
  (substitute F).comp (LinearMap.fst R (PolyCoeff A) (PolyCoeff A))

/-- The actual linear homotopy `h(a,b)=(0,−Q_F(a))`. -/
def splitHomotopy (F : A →ₗ[R] A) : SplitCartan A →ₗ[R] SplitCartan A :=
  LinearMap.prod 0 (-(divideXSub F).comp (LinearMap.fst R (PolyCoeff A) (PolyCoeff A)))

theorem splitIncl_apply (a : A) : splitIncl (R := R) a = (Finsupp.single 0 a, 0) := rfl
theorem splitEval_apply (F : A →ₗ[R] A) (p : SplitCartan A) :
    splitEval F p = substitute F p.1 := rfl
theorem splitHomotopy_apply (F : A →ₗ[R] A) (p : SplitCartan A) :
    splitHomotopy F p = (0, -divideXSub F p.1) := rfl

theorem splitIncl_chain (d F : A →ₗ[R] A) (a : A) :
    splitD d F (splitIncl (R := R) a) = splitIncl (R := R) (d a) := by
  simp [splitIncl_apply, splitD_apply]

theorem splitEval_chain (d F : A →ₗ[R] A)
    (h : ∀ a, d (F a) = F (d a)) (p : SplitCartan A) :
    splitEval F (splitD d F p) = d (splitEval F p) := by
  rcases p with ⟨a,b⟩
  simp [splitD_apply, splitEval_apply, substitute_xSub, substitute_commutes d F F h]

theorem splitEval_incl (F : A →ₗ[R] A) (a : A) : splitEval F (splitIncl (R := R) a) = a := by
  exact substitute_const F a

theorem split_deformation (d F : A →ₗ[R] A)
    (h : ∀ a, d (F a) = F (d a)) (p : SplitCartan A) :
    splitD d F (splitHomotopy F p) + splitHomotopy F (splitD d F p) =
      p - splitIncl (R := R) (splitEval F p) := by
  rcases p with ⟨a,b⟩
  simp [splitD_apply, splitHomotopy_apply, splitIncl_apply, splitEval_apply,
    monic_divide_right, divide_monic_left, divide_commutes d F F h]

/-- Each boundary is a cycle, regarded as the specific element of the kernel. -/
def toCycles (d : V →ₗ[R] V) (h : ∀ a, d (d a) = 0) : V →ₗ[R] LinearMap.ker d :=
  d.codRestrict _ (fun a => h a)

abbrev actualH (d : V →ₗ[R] V) (h : ∀ a, d (d a) = 0) :=
  LinearMap.ker d ⧸ LinearMap.range (toCycles d h)

def mapCycles (d : V →ₗ[R] V) (e : J →ₗ[R] J) (f : V →ₗ[R] J)
    (hf : ∀ a, e (f a) = f (d a)) : LinearMap.ker d →ₗ[R] LinearMap.ker e :=
  (f.comp (LinearMap.ker d).subtype).codRestrict _
    (fun a => by change e (f a) = 0; rw [hf, a.property, map_zero])

/-- A chain map acts on the literal cycle quotient. -/
def mapActualH (d : V →ₗ[R] V) (e : J →ₗ[R] J)
    (hd : ∀ a, d (d a) = 0) (he : ∀ b, e (e b) = 0)
    (f : V →ₗ[R] J) (hf : ∀ a, e (f a) = f (d a)) :
    actualH d hd →ₗ[R] actualH e he :=
  (LinearMap.range (toCycles d hd)).liftQ
    ((LinearMap.range (toCycles e he)).mkQ.comp (mapCycles d e f hf)) (by
      rintro _ ⟨a,rfl⟩
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨f a, ?_⟩
      apply Subtype.ext
      exact hf a)

theorem mapActualH_mk (d : V →ₗ[R] V) (e : J →ₗ[R] J)
    (hd : ∀ a, d (d a) = 0) (he : ∀ b, e (e b) = 0)
    (f : V →ₗ[R] J) (hf : ∀ a, e (f a) = f (d a)) (a : LinearMap.ker d) :
    mapActualH d e hd he f hf (Submodule.Quotient.mk a) =
        Submodule.Quotient.mk (mapCycles d e f hf a) := rfl

/-- The cohomology map is induced by the constant-polynomial inclusion,
with inverse induced by evaluation at the curvature. -/
def splitCartanHEquiv (d F : A →ₗ[R] A) (hd : ∀ a, d (d a) = 0)
    (h : ∀ a, d (F a) = F (d a)) :
    actualH d hd ≃ₗ[R] actualH (splitD d F) (splitD_squared d F hd h) := by
  let e := splitD d F
  let he := splitD_squared d F hd h
  let hi : ∀ a, e (splitIncl (R := R) a) = splitIncl (R := R) (d a) := splitIncl_chain d F
  let hp : ∀ p, d (splitEval F p) = splitEval F (e p) :=
    fun p => (splitEval_chain d F h p).symm
  let I := mapActualH d e hd he splitIncl hi
  let P := mapActualH e d he hd (splitEval F) hp
  refine { I with invFun := P, left_inv := ?_, right_inv := ?_ }
  · intro x
    refine Submodule.Quotient.induction_on _ x (fun a => ?_)
    change P (I (Submodule.Quotient.mk a)) = _
    dsimp only [P,I]
    rw [mapActualH_mk, mapActualH_mk]
    congr 1
    apply Subtype.ext
    exact splitEval_incl F a
  · intro x
    refine Submodule.Quotient.induction_on _ x (fun p => ?_)
    change I (P (Submodule.Quotient.mk p)) = _
    dsimp only [P,I]
    rw [mapActualH_mk, mapActualH_mk]
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-splitHomotopy F p, ?_⟩
    apply Subtype.ext
    have hp0 : e p = 0 := p.property
    have hh := split_deformation d F h (p : SplitCartan A)
    change e (splitHomotopy F p) + splitHomotopy F (e p) =
      (p : SplitCartan A) - splitIncl (R := R) (splitEval F p) at hh
    rw [hp0, map_zero, add_zero] at hh
    change e (-splitHomotopy F p) =
      splitIncl (R := R) (splitEval F p) - (p : SplitCartan A)
    rw [map_neg, hh, neg_sub]

end CannasHarness.Smooth.Ch30CartanPrincipal

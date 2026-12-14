import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Actual continuous alternating wedge with a one-tensor.
The sign of phases in the first position and the original
even-degree horizontal-first wedge are both calibrated. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30ActualReferenceTopFrame

variable {E W X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {m : ℕ}

def bookNativeOneTensorLinear (A : E [⋀^Fin 1]→L[ℝ]ℝ) : E→L[ℝ]ℝ :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    A.curryLeft

theorem book_native_one_tensor_linear_eval (A : E [⋀^Fin 1]→L[ℝ]ℝ) (v : E) :
    bookNativeOneTensorLinear A v=A ![v] := by
  change A.curryLeft v (0 : Fin 0→E)=A ![v]
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i
  rfl

/-- True `α ∧ Ω` finite projective alternatization with the
usual one-tensor wedge normalization, not a determinant
defined only on the chosen frame. -/
def bookNativeOneWedge (a : E→L[ℝ]ℝ) (T : E [⋀^Fin m]→L[ℝ]ℝ) :
    E [⋀^Fin (m+1)]→L[ℝ]ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (a.smulRight T)

def bookNativeWedgeRightOne (T : E [⋀^Fin m]→L[ℝ]ℝ) (a : E→L[ℝ]ℝ) :
    E [⋀^Fin (m+1)]→L[ℝ]ℝ :=
  (-1:ℝ)^m • bookNativeOneWedge a T

theorem book_native_wedge_right_one_even (k : ℕ) (T : E [⋀^Fin (2*k)]→L[ℝ]ℝ) (a : E→L[ℝ]ℝ) :
    bookNativeWedgeRightOne T a=bookNativeOneWedge a T := by
  simp [bookNativeWedgeRightOne,pow_mul]

theorem book_native_one_wedge_pullback (J : X→L[ℝ]E) (a : E→L[ℝ]ℝ)
    (T : E [⋀^Fin m]→L[ℝ]ℝ) :
    (bookNativeOneWedge a T).compContinuousLinearMap J=
      bookNativeOneWedge (a.comp J) (T.compContinuousLinearMap J) := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [bookNativeOneWedge,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousLinearMap.comp_apply]
  rfl

theorem book_native_one_wedge_linear_add (a b : E→L[ℝ]ℝ) (T : E [⋀^Fin m]→L[ℝ]ℝ) :
    bookNativeOneWedge (a+b) T=bookNativeOneWedge a T+bookNativeOneWedge b T := by
  have h : (a+b).smulRight T=a.smulRight T+b.smulRight T := by
    ext x v
    simp [ContinuousLinearMap.smulRight_apply,add_smul]
  rw [bookNativeOneWedge,h,ContinuousAlternatingMap.alternatizeUncurryFin_add]
  rfl

theorem book_native_continuous_alt_above_dim_zero [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ W=m) (A : W [⋀^Fin (m+1)]→L[ℝ]ℝ) : A=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change A.toAlternatingMap v=0
  apply A.toAlternatingMap.map_linearDependent v
  intro hi
  have hle := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,hd] at hle
  omega

/-- Direct signed evaluation: only the true first vertical
column contributes, since the horizontal covariant tensor
vanishes when a remaining argument is that vertical vector. -/
theorem book_native_one_wedge_split_frame (d : E→L[ℝ]W) (a : E→L[ℝ]ℝ)
    (T : W [⋀^Fin m]→L[ℝ]ℝ) (x : E) (v : Fin m→E) (hx : d x=0) :
    (bookNativeOneWedge a (T.compContinuousLinearMap d)) (Fin.cons x v)=
      a x*T (d∘v) := by
  rw [bookNativeOneWedge,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have hz (i : Fin m) :
      T (d∘Fin.removeNth (α:=fun _=>E) i.succ (Fin.cons x v))=0 := by
    let q : Fin m := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
    have hp : q.castSucc < i.succ := by
      change (0 : ℕ) < i.val+1
      omega
    apply T.map_coord_zero q
    change d ((Fin.cons x v : Fin (m+1)→E) (i.succ.succAbove q))=0
    rw [Fin.succAbove_of_castSucc_lt _ _ hp]
    change d x=0
    exact hx
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,Fin.tail_cons,
    ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul,hz,mul_zero]
  simp only [smul_zero,Finset.sum_const_zero,add_zero]

/-- Full alternating tensor identity on the entire product
tangent space. Any nonvertical part of the one-tensor drops
out in exact top horizontal degree. -/
theorem book_native_top_wedge_entire_product [FiniteDimensional ℝ W]
    (hd : Module.finrank ℝ W=m) (d : E→L[ℝ]W) (a : E→L[ℝ]ℝ)
    (T : W [⋀^Fin m]→L[ℝ]ℝ) (J : (ℝ×W)→L[ℝ]E)
    (hJ : d.comp J=ContinuousLinearMap.snd ℝ ℝ W) (hV : a (J (1,0))=1) :
    (bookNativeOneWedge a (T.compContinuousLinearMap d)).compContinuousLinearMap J=
      bookNativeOneWedge (ContinuousLinearMap.fst ℝ ℝ W)
        (T.compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ W)) := by
  let S := ContinuousLinearMap.snd ℝ ℝ W
  let F := ContinuousLinearMap.fst ℝ ℝ W
  let H := ContinuousLinearMap.inr ℝ ℝ W
  let u := a.comp J
  let b := u.comp H
  have hu (r : ℝ) : u (r,0)=r := by
    have hr : (r,(0:W))=r • ((1:ℝ),(0:W)) := by ext <;> simp
    rw [hr,u.map_smul]
    change r • a (J (1,0))=r
    rw [hV,smul_eq_mul,mul_one]
  have hu' : u=F+b.comp S := by
    apply ContinuousLinearMap.ext
    rintro ⟨r,v⟩
    change u (r,v)=r+u (0,v)
    have he : (r,v)=((r,0):ℝ×W)+(0,v) := by simp
    calc
      _ = u (((r,0):ℝ×W)+(0,v)) := congrArg u he
      _ = _ := by rw [u.map_add,hu]
  have hcomp : (T.compContinuousLinearMap d).compContinuousLinearMap J=T.compContinuousLinearMap S := by
    apply ContinuousAlternatingMap.ext
    intro v
    change T (d∘(J∘v))=T (S∘v)
    exact congrArg (fun V : (ℝ×W)→L[ℝ]W=>T (V∘v)) hJ
  rw [book_native_one_wedge_pullback,hcomp]
  change bookNativeOneWedge u (T.compContinuousLinearMap S)=_
  rw [hu',book_native_one_wedge_linear_add,
    ←book_native_one_wedge_pullback S b T,
    book_native_continuous_alt_above_dim_zero hd (bookNativeOneWedge b T)]
  have h0 : (0 : W [⋀^Fin (m+1)]→L[ℝ]ℝ).compContinuousLinearMap S=0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  rw [h0,add_zero]

#print axioms book_native_one_tensor_linear_eval
#print axioms book_native_wedge_right_one_even
#print axioms book_native_one_wedge_pullback
#print axioms book_native_one_wedge_linear_add
#print axioms book_native_continuous_alt_above_dim_zero
#print axioms book_native_one_wedge_split_frame
#print axioms book_native_top_wedge_entire_product
end CannasHarness.Smooth.Ch30ActualReferenceTopFrame

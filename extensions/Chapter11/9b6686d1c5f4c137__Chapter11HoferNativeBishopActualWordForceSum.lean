import CannasHarness.Chapter11HoferNativeBishopActualWordMonomialDerivative

/-! The finite derivative of the genuine sum retains every term,
including repeated ordered terms, instead of selecting terms by
a set of their names. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19700000
set_option synthInstance.maxHeartbeats 1140000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def nativeBishopCRForceSum (A : F→F→L[ℝ]F) (f : P→F) (l : List NativeBishopCRForceTerm) (z : P) : F :=
  (l.map (fun t=>t.eval A f z)).sum

theorem native_bishop_CR_force_sum_append
    (A : F→F→L[ℝ]F) (f : P→F) (l l' : List NativeBishopCRForceTerm) (z : P) :
    nativeBishopCRForceSum A f (l++l') z=nativeBishopCRForceSum A f l z+nativeBishopCRForceSum A f l' z := by
  simp [nativeBishopCRForceSum,List.sum_append]

theorem native_bishop_CR_actual_force_sum_directional_derivative
    (A : F→F→L[ℝ]F) (f : P→F) (l : List NativeBishopCRForceTerm) (z : P) (e : NativeBishopCRAxis)
    (hA : ContDiffAt ℝ ∞ A (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    DifferentiableAt ℝ (nativeBishopCRForceSum A f l) z ∧
      fderiv ℝ (nativeBishopCRForceSum A f l) z (nativeBishopCRWordDirection e)=
        nativeBishopCRForceSum A f (l.flatMap (fun t=>t.variationTerms e)) z := by
  induction l with
  | nil =>
    change DifferentiableAt ℝ (fun _:P=>(0:F)) z ∧
      fderiv ℝ (fun _:P=>(0:F)) z (nativeBishopCRWordDirection e)=0
    exact ⟨differentiableAt_const _,by simp⟩
  | cons t l hl =>
    have ht := t.actual_directional_derivative A f z e hA hf
    have hVar : nativeBishopCRForceSum A f (t.variationTerms e) z=
        (t.growLast e).eval A f z+(t.growCoefficient e).eval A f z+ ∑ i,(t.growArg e i).eval A f z := by
      simp [nativeBishopCRForceSum,NativeBishopCRForceTerm.variationTerms,List.map_ofFn,
        List.sum_ofFn,Function.comp_apply,add_assoc]
    change DifferentiableAt ℝ (fun y=>t.eval A f y+nativeBishopCRForceSum A f l y) z ∧
      fderiv ℝ (fun y=>t.eval A f y+nativeBishopCRForceSum A f l y) z (nativeBishopCRWordDirection e)=
        nativeBishopCRForceSum A f (t.variationTerms e++l.flatMap (fun q=>q.variationTerms e)) z
    refine ⟨ht.1.add hl.1,?_⟩
    have hD : fderiv ℝ (fun y=>t.eval A f y+nativeBishopCRForceSum A f l y) z=
        fderiv ℝ (t.eval A f) z+fderiv ℝ (nativeBishopCRForceSum A f l) z :=
      (ht.1.hasFDerivAt.add hl.1.hasFDerivAt).fderiv
    rw [hD,add_apply,ht.2,hl.2,native_bishop_CR_force_sum_append,hVar]

def nativeBishopCRWordForce (A : F→F→L[ℝ]F) (f : P→F) (w : NativeBishopCRWord) : P→F :=
  nativeBishopCRForceSum A f (nativeBishopCRWordForceTerms w)

#print axioms native_bishop_CR_actual_force_sum_directional_derivative
end CannasHarness.Smooth.Ch11HoferNativeBubble

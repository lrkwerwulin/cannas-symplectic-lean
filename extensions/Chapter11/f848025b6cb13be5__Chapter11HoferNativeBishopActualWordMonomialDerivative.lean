import CannasHarness.Chapter11HoferNativeBishopWordForceBookkeeping

/-! Exact derivative of one true source monomial at an arbitrary
finite order. The moving coefficient is the actual iterated
Fréchet derivative of A; every term updates the real native jet
slot, with the ordered axes and multiplicity unchanged. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19800000
set_option synthInstance.maxHeartbeats 1190000
noncomputable section
open Set Filter Metric Function Topology
open scoped BigOperators ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def NativeBishopCRForceTerm.eval (t : NativeBishopCRForceTerm) (A : F→F→L[ℝ]F) (f : P→F) (z : P) : F :=
  iteratedFDeriv ℝ t.degree A (f z) (fun i=>nativeBishopCRWordJet f (t.args i) z)
    (nativeBishopCRWordJet f t.last z)

theorem NativeBishopCRForceTerm.eval_operatorTerm
    (A : F→F→L[ℝ]F) (f : P→F) (e : NativeBishopCRAxis) (w : NativeBishopCRWord) (z : P) :
    (NativeBishopCRForceTerm.operatorTerm e w).eval A f z=
      fderiv ℝ A (f z) (fderiv ℝ f z (nativeBishopCRWordDirection e))
        (fderiv ℝ (nativeBishopCRWordJet f w) z domainS) := by
  simp [NativeBishopCRForceTerm.eval,NativeBishopCRForceTerm.operatorTerm,nativeBishopCRWordJet,nativeBishopCRJet]

theorem NativeBishopCRForceTerm.actual_directional_derivative
    (t : NativeBishopCRForceTerm) (A : F→F→L[ℝ]F) (f : P→F) (z : P) (e : NativeBishopCRAxis)
    (hA : ContDiffAt ℝ ∞ A (f z)) (hf : ContDiffAt ℝ ∞ f z) :
    DifferentiableAt ℝ (t.eval A f) z ∧ fderiv ℝ (t.eval A f) z (nativeBishopCRWordDirection e)=
      (t.growLast e).eval A f z+(t.growCoefficient e).eval A f z+
        ∑ i,(t.growArg e i).eval A f z := by
  let s := nativeBishopCRWordDirection e
  let M := iteratedFDeriv ℝ t.degree A
  let C := M∘f
  let C' := (fderiv ℝ M (f z)).comp (fderiv ℝ f z)
  let P₀ := fun i=>nativeBishopCRWordJet f (t.args i)
  let P₁ := fun i=>fderiv ℝ (P₀ i) z
  let q := nativeBishopCRWordJet f t.last
  let q' := fderiv ℝ q z
  let U := fun y=>C y (fun i=>P₀ i y)
  have hM : ContDiffAt ℝ 1 M (f z) := hA.iteratedFDeriv_right (i:=t.degree)
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)+(t.degree:ℕ∞)≤⊤ from le_top))
  have hC : HasFDerivAt C C' z :=
    (hM.differentiableAt one_ne_zero).hasFDerivAt.comp z (hf.differentiableAt (by simp)).hasFDerivAt
  have hP (i : Fin t.degree) : HasFDerivAt (P₀ i) (P₁ i) z :=
    ((native_bishop_CR_word_jet_smooth_at f z hf (t.args i)).differentiableAt (by simp)).hasFDerivAt
  have hq : HasFDerivAt q q' z :=
    ((native_bishop_CR_word_jet_smooth_at f z hf t.last).differentiableAt (by simp)).hasFDerivAt
  have hU :
      HasFDerivAt U
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin t.degree=>F) (F→L[ℝ]F)
          (fun i=>P₀ i z)).comp C' + ∑ i,((C z).toContinuousLinearMap (fun j=>P₀ j z) i).comp (P₁ i)) z :=
    hC.continuousMultilinearMap_apply hP
  have hFinal := hU.clm_apply hq
  refine ⟨hFinal.differentiableAt,?_⟩
  have hLast : (t.growLast e).eval A f z=U z (q' s) := rfl
  let args' : Fin (t.degree+1)→NativeBishopCRWord :=
    Fin.cons (α:=fun _ : Fin (t.degree+1)=>NativeBishopCRWord) [e] t.args
  have hCons : (fun i=>nativeBishopCRWordJet f (args' i) z)=
      Fin.cons (fderiv ℝ f z s) (fun i=>P₀ i z) := by
    funext i
    exact Fin.cases (by simp [args',nativeBishopCRWordJet,nativeBishopCRJet,s])
      (fun j=>by simp [args',P₀]) i
  have hCoeff : (t.growCoefficient e).eval A f z=(C' s) (fun i=>P₀ i z) (q z) := by
    change iteratedFDeriv ℝ (t.degree+1) A (f z)
      (fun i=>nativeBishopCRWordJet f (args' i) z) (q z)=_
    rw [hCons,iteratedFDeriv_succ_apply_left]
    simp [C',M,Fin.tail_cons]
  have hUpdate (i : Fin t.degree) :
      (fun j=>nativeBishopCRWordJet f ((Function.update t.args i (e::t.args i)) j) z)=
        Function.update (fun j=>P₀ j z) i (P₁ i s) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [nativeBishopCRWordJet,nativeBishopCRJet,P₀,P₁,s]
    · simp [Function.update_of_ne h,P₀]
  have hArg (i : Fin t.degree) :
      (t.growArg e i).eval A f z=
        (C z).toContinuousLinearMap (fun j=>P₀ j z) i (P₁ i s) (q z) := by
    change M (f z) (fun j=>nativeBishopCRWordJet f ((Function.update t.args i (e::t.args i)) j) z)
      (q z)=_
    rw [hUpdate]
    rfl
  change fderiv ℝ (fun y=>U y (q y)) z s=_
  rw [hFinal.fderiv,hLast,hCoeff]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousMultilinearMap.apply_apply,sum_apply]
  simp only [←hArg,add_assoc]

#print axioms NativeBishopCRForceTerm.eval_operatorTerm
#print axioms NativeBishopCRForceTerm.actual_directional_derivative
end CannasHarness.Smooth.Ch11HoferNativeBubble

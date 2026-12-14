import CannasHarness.Chapter17ActualKodairaThurstonKahlerPrimitiveWedge
import CannasHarness.Chapter17ActualKodairaThurstonGridNoPositiveExterior
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Obstruction to any smooth closed two-form taming the displayed
complex structure on the same Kodaira–Thurston quotient. The natural
primitive wedge has an actual strictly positive top derivative, which
contradicts the exact even-grid argument. This does not quantify over
other complex structures. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10500000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

def ktKahlerEvalTwo (A : KTComplex → KTKahlerModelTwo) (u v : KTComplex)
    (w : KTComplex) : ℝ := A w ![u,v]

theorem ktKahlerEvalTwo_hasFDerivAt (A : KTComplex → KTKahlerModelTwo) (w u v : KTComplex)
    (hA : DifferentiableAt ℝ A w) :
    HasFDerivAt (ktKahlerEvalTwo A u v)
      ((ContinuousAlternatingMap.apply ℝ KTComplex ℝ ![u,v]).comp (fderiv ℝ A w)) w :=
  (ContinuousAlternatingMap.apply ℝ KTComplex ℝ ![u,v]).hasFDerivAt.comp w hA.hasFDerivAt

theorem ktKahlerEvalTwo_fderiv (A : KTComplex → KTKahlerModelTwo) (w u v p : KTComplex)
    (hA : DifferentiableAt ℝ A w) :
    fderiv ℝ (ktKahlerEvalTwo A u v) w p = (fderiv ℝ A w p) ![u,v] := by
  rw [(ktKahlerEvalTwo_hasFDerivAt A w u v hA).fderiv]
  rfl

private theorem ktKahlerClosedTriple (A : KTComplex → KTKahlerModelTwo) (w p u v : KTComplex)
    (hA : DifferentiableAt ℝ A w)
    (hc : ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A w) = 0) :
    fderiv ℝ (ktKahlerEvalTwo A u v) w p -
      fderiv ℝ (ktKahlerEvalTwo A p v) w u +
      fderiv ℝ (ktKahlerEvalTwo A p u) w v = 0 := by
  have h := congrArg (fun a : KTKahlerModelThree => a ![p,u,v]) hc
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three] at h
  have h0 : Fin.removeNth (0:Fin 3) ![p,u,v] = ![u,v] := by funext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1:Fin 3) ![p,u,v] = ![p,v] := by funext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2:Fin 3) ![p,u,v] = ![p,u] := by funext i; fin_cases i <;> rfl
  have hlast : (![p,u,v] : Fin 3 → KTComplex) (2 : Fin 3) = v := rfl
  norm_num [h0,h1,h2,hlast] at h
  rw [ktKahlerEvalTwo_fderiv A w u v p hA,ktKahlerEvalTwo_fderiv A w p v u hA,
    ktKahlerEvalTwo_fderiv A w p u v hA]
  linarith only [h]

private theorem ktKahlerFaceBasis0 :
    ktGridFaceBasis 0 = ![ktGridBasis 1, ktGridBasis 2, ktGridBasis 3] := by
  funext i
  fin_cases i
  · change ktGridBasis ((0 : Fin 4).succAbove (0 : Fin 3)) = ktGridBasis 1
    exact congrArg ktGridBasis (by decide : (0 : Fin 4).succAbove (0 : Fin 3) = 1)
  · change ktGridBasis ((0 : Fin 4).succAbove (1 : Fin 3)) = ktGridBasis 2
    exact congrArg ktGridBasis (by decide : (0 : Fin 4).succAbove (1 : Fin 3) = 2)
  · change ktGridBasis ((0 : Fin 4).succAbove (2 : Fin 3)) = ktGridBasis 3
    exact congrArg ktGridBasis (by decide : (0 : Fin 4).succAbove (2 : Fin 3) = 3)

private theorem ktKahlerFaceBasis1 :
    ktGridFaceBasis 1 = ![ktGridBasis 0, ktGridBasis 2, ktGridBasis 3] := by
  funext i
  fin_cases i
  · change ktGridBasis ((1 : Fin 4).succAbove (0 : Fin 3)) = ktGridBasis 0
    exact congrArg ktGridBasis (by decide : (1 : Fin 4).succAbove (0 : Fin 3) = 0)
  · change ktGridBasis ((1 : Fin 4).succAbove (1 : Fin 3)) = ktGridBasis 2
    exact congrArg ktGridBasis (by decide : (1 : Fin 4).succAbove (1 : Fin 3) = 2)
  · change ktGridBasis ((1 : Fin 4).succAbove (2 : Fin 3)) = ktGridBasis 3
    exact congrArg ktGridBasis (by decide : (1 : Fin 4).succAbove (2 : Fin 3) = 3)

private theorem ktKahlerFaceBasis2 :
    ktGridFaceBasis 2 = ![ktGridBasis 0, ktGridBasis 1, ktGridBasis 3] := by
  funext i
  fin_cases i
  · change ktGridBasis ((2 : Fin 4).succAbove (0 : Fin 3)) = ktGridBasis 0
    exact congrArg ktGridBasis (by decide : (2 : Fin 4).succAbove (0 : Fin 3) = 0)
  · change ktGridBasis ((2 : Fin 4).succAbove (1 : Fin 3)) = ktGridBasis 1
    exact congrArg ktGridBasis (by decide : (2 : Fin 4).succAbove (1 : Fin 3) = 1)
  · change ktGridBasis ((2 : Fin 4).succAbove (2 : Fin 3)) = ktGridBasis 3
    exact congrArg ktGridBasis (by decide : (2 : Fin 4).succAbove (2 : Fin 3) = 3)

private theorem ktKahlerFaceBasis3 :
    ktGridFaceBasis 3 = ![ktGridBasis 0, ktGridBasis 1, ktGridBasis 2] := by
  funext i
  fin_cases i
  · change ktGridBasis ((3 : Fin 4).succAbove (0 : Fin 3)) = ktGridBasis 0
    exact congrArg ktGridBasis (by decide : (3 : Fin 4).succAbove (0 : Fin 3) = 0)
  · change ktGridBasis ((3 : Fin 4).succAbove (1 : Fin 3)) = ktGridBasis 1
    exact congrArg ktGridBasis (by decide : (3 : Fin 4).succAbove (1 : Fin 3) = 1)
  · change ktGridBasis ((3 : Fin 4).succAbove (2 : Fin 3)) = ktGridBasis 2
    exact congrArg ktGridBasis (by decide : (3 : Fin 4).succAbove (2 : Fin 3) = 2)

private theorem ktKahlerThetaBasis0 (w : KTComplex) :
    ktPositivePrimitiveCoefficient w (ktGridBasis 0) = 0 := by
  rw [ktPositivePrimitiveCoefficient_eval]
  have hb : ktGridBasis (0 : Fin 4) = ((1:ℂ),0) := rfl
  rw [hb]
  norm_num

private theorem ktKahlerThetaBasis1 (w : KTComplex) :
    ktPositivePrimitiveCoefficient w (ktGridBasis 1) = w.1.re := by
  rw [ktPositivePrimitiveCoefficient_eval]
  have hb : ktGridBasis (1 : Fin 4) = (Complex.I,0) := rfl
  rw [hb]
  norm_num

private theorem ktKahlerThetaBasis2 (w : KTComplex) :
    ktPositivePrimitiveCoefficient w (ktGridBasis 2) = -1 := by
  rw [ktPositivePrimitiveCoefficient_eval]
  have hb : ktGridBasis (2 : Fin 4) = ((0:ℂ),1) := rfl
  rw [hb]
  norm_num

private theorem ktKahlerThetaBasis3 (w : KTComplex) :
    ktPositivePrimitiveCoefficient w (ktGridBasis 3) = 0 := by
  rw [ktPositivePrimitiveCoefficient_eval]
  have hb : ktGridBasis (3 : Fin 4) = ((0:ℂ),Complex.I) := rfl
  rw [hb]
  norm_num

private theorem ktKahlerWedge_component (A : KTComplex → KTKahlerModelTwo)
    (q : Fin 4) (w : KTComplex) :
    ktGridEvalScalar (ktKahlerPrimitiveWedge A) q w =
    let a := w.1.re
    let Q := fun (i j : Fin 4) => ktKahlerEvalTwo A (ktGridBasis i) (ktGridBasis j) w
    match q.val with
    | 0 => a * Q 2 3 + Q 1 3
    | 1 => Q 0 3
    | 2 => - (a * Q 0 3)
    | _ => - (a * Q 0 2) - Q 0 1 := by
  fin_cases q
  · change ktKahlerPrimitiveWedge A w (ktGridFaceBasis 0) =
      w.1.re * ktKahlerEvalTwo A (ktGridBasis 2) (ktGridBasis 3) w +
        ktKahlerEvalTwo A (ktGridBasis 1) (ktGridBasis 3) w
    unfold ktKahlerPrimitiveWedge
    rw [ktKahlerFaceBasis0,ktKahlerWedgeOneTwo_formula,ktKahlerThetaBasis1,ktKahlerThetaBasis2,ktKahlerThetaBasis3]
    norm_num [ktKahlerEvalTwo]
  · change ktKahlerPrimitiveWedge A w (ktGridFaceBasis 1) =
      ktKahlerEvalTwo A (ktGridBasis 0) (ktGridBasis 3) w
    unfold ktKahlerPrimitiveWedge
    rw [ktKahlerFaceBasis1,ktKahlerWedgeOneTwo_formula,ktKahlerThetaBasis0,ktKahlerThetaBasis2,ktKahlerThetaBasis3]
    norm_num [ktKahlerEvalTwo]
  · change ktKahlerPrimitiveWedge A w (ktGridFaceBasis 2) =
      -(w.1.re * ktKahlerEvalTwo A (ktGridBasis 0) (ktGridBasis 3) w)
    unfold ktKahlerPrimitiveWedge
    rw [ktKahlerFaceBasis2,ktKahlerWedgeOneTwo_formula,ktKahlerThetaBasis0,ktKahlerThetaBasis1,ktKahlerThetaBasis3]
    norm_num [ktKahlerEvalTwo]
  · change ktKahlerPrimitiveWedge A w (ktGridFaceBasis 3) =
      -(w.1.re * ktKahlerEvalTwo A (ktGridBasis 0) (ktGridBasis 2) w) -
        ktKahlerEvalTwo A (ktGridBasis 0) (ktGridBasis 1) w
    unfold ktKahlerPrimitiveWedge
    rw [ktKahlerFaceBasis3,ktKahlerWedgeOneTwo_formula,ktKahlerThetaBasis0,ktKahlerThetaBasis1,ktKahlerThetaBasis2]
    norm_num [ktKahlerEvalTwo,sub_eq_add_neg]

theorem ktKahlerPrimitiveWedge_exterior_top (A : KTComplex → KTKahlerModelTwo)
    (hS : ContDiff ℝ ∞ A) (w : KTComplex)
    (hc : ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ A w) = 0) :
    (ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (ktKahlerPrimitiveWedge A) w)) ktGridBasis =
      A w ![ktGridBasis 2,ktGridBasis 3] := by
  let Q := fun (i j : Fin 4) => ktKahlerEvalTwo A (ktGridBasis i) (ktGridBasis j)
  let R := fun (t i j : Fin 4) => fderiv ℝ (Q i j) w (ktGridBasis t)
  let a := fun (x : KTComplex) => x.1.re
  let P := fun (q : Fin 4) => ktGridEvalScalar (ktKahlerPrimitiveWedge A) q
  let U := fun (q : Fin 4) => ktGridTruePartials (ktKahlerPrimitiveWedge A) w q
  have hA := hS.differentiable (by decide) w
  have hA' (i j : Fin 4) : HasFDerivAt (Q i j) (fderiv ℝ (Q i j) w) w :=
    (ktKahlerEvalTwo_hasFDerivAt A w (ktGridBasis i) (ktGridBasis j) hA).differentiableAt.hasFDerivAt
  have da : HasFDerivAt a ktPositiveZetaRe w := ktPositiveZetaRe.hasFDerivAt
  have p0 : P 0 = fun x => a x * Q 2 3 x + Q 1 3 x := funext (ktKahlerWedge_component A 0)
  have p1 : P 1 = Q 0 3 := funext (ktKahlerWedge_component A 1)
  have p2 : P 2 = fun x => -(a x * Q 0 3 x) := funext (ktKahlerWedge_component A 2)
  have p3 : P 3 = fun x => -(a x * Q 0 2 x) - Q 0 1 x := funext (ktKahlerWedge_component A 3)
  have a0 : ktPositiveZetaRe (ktGridBasis 0) = 1 := by simp [ktPositiveZetaRe,ktGridBasis]
  have a2 : ktPositiveZetaRe (ktGridBasis 2) = 0 := by simp [ktPositiveZetaRe,ktGridBasis]
  have a3 : ktPositiveZetaRe (ktGridBasis 3) = 0 := by simp [ktPositiveZetaRe,ktGridBasis]
  have u0 : U 0 = a w * R 0 2 3 + Q 2 3 w + R 0 1 3 := by
    change fderiv ℝ (P 0) w (ktGridBasis 0) = _
    have hd : HasFDerivAt (fun x => a x * Q 2 3 x + Q 1 3 x)
        (a w • fderiv ℝ (Q 2 3) w + Q 2 3 w • ktPositiveZetaRe + fderiv ℝ (Q 1 3) w) w :=
      (da.mul (hA' 2 3)).add (hA' 1 3)
    rw [p0,hd.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,a0,
      mul_one,R,Q]
  have u1 : U 1 = R 1 0 3 := by
    change fderiv ℝ (P 1) w (ktGridBasis 1) = _
    rw [p1]
  have u2 : U 2 = -(a w * R 2 0 3) := by
    change fderiv ℝ (P 2) w (ktGridBasis 2) = _
    have hd : HasFDerivAt (fun x => -(a x * Q 0 3 x))
        (-(a w • fderiv ℝ (Q 0 3) w + Q 0 3 w • ktPositiveZetaRe)) w :=
      (da.mul (hA' 0 3)).neg
    rw [p2,hd.fderiv]
    simp only [neg_apply,add_apply,smul_apply,
      smul_eq_mul,a2,mul_zero,add_zero,R,Q]
  have u3 : U 3 = -(a w * R 3 0 2) - R 3 0 1 := by
    change fderiv ℝ (P 3) w (ktGridBasis 3) = _
    have hd : HasFDerivAt (fun x => -(a x * Q 0 2 x) - Q 0 1 x)
        (-(a w • fderiv ℝ (Q 0 2) w + Q 0 2 w • ktPositiveZetaRe) - fderiv ℝ (Q 0 1) w) w :=
      ((da.mul (hA' 0 2)).neg.sub (hA' 0 1))
    rw [p3,hd.fderiv]
    simp only [neg_apply,sub_apply,add_apply,
      smul_apply,smul_eq_mul,a3,mul_zero,add_zero,R,Q]
  have c0 : R 0 2 3 - R 2 0 3 + R 3 0 2 = 0 :=
    ktKahlerClosedTriple A w (ktGridBasis 0) (ktGridBasis 2) (ktGridBasis 3) hA hc
  have c1 : R 0 1 3 - R 1 0 3 + R 3 0 1 = 0 :=
    ktKahlerClosedTriple A w (ktGridBasis 0) (ktGridBasis 1) (ktGridBasis 3) hA hc
  have hC1 : ContDiff ℝ 1 (ktKahlerPrimitiveWedge A) :=
    (ktKahlerPrimitiveWedge_contDiff A hS).of_le (by decide)
  rw [ktGridTrueSignedDerivative_actual_exterior _ hC1]
  change (∑ q : Fin 4, (-1:ℝ)^q.val * U q) = Q 2 3 w
  rw [Fin.sum_univ_four,u0,u1,u2,u3]
  norm_num
  calc
    _ = Q 2 3 w + a w * (R 0 2 3 - R 2 0 3 + R 3 0 2) +
        (R 0 1 3 - R 1 0 3 + R 3 0 1) := by ring
    _ = _ := by rw [c0,c1,mul_zero,add_zero,add_zero]

/-- Stronger than incompatibility with a Kähler form for the displayed
J alone: no smooth closed two-form even tames that actual J. -/
theorem ktActualOriginalExhibitedComplex_no_smooth_closed_taming :
    ¬ ∃ Ω : KTNativeTwoForm,
      KTAtlasTwoFormSmooth Ω ∧ KTAtlasTwoFormClosed Ω ∧ KTNativeTamesExhibitedComplex Ω := by
  rintro ⟨Ω,hs,hc,ht⟩
  let A := ktActualComplexCoverTwoForm Ω
  let β := ktKahlerPrimitiveWedge A
  have hA : ContDiff ℝ ∞ A := ktActualComplexCoverTwoForm_contDiff Ω hs
  have hβ : ContDiff ℝ 1 β := (ktKahlerPrimitiveWedge_contDiff A hA).of_le (by decide)
  have hi : ktGridDeckInvariant 3 β :=
    ktKahlerPrimitiveWedge_deck A (ktActualComplexCoverTwoForm_deck Ω)
  apply ktGrid_actual_no_strictly_positive_exterior_on_box β hβ hi
  intro w _
  rw [ktKahlerPrimitiveWedge_exterior_top A hA w (ktActualComplexCoverTwoForm_closed Ω hc w)]
  exact ktActualComplexCoverTwoForm_taming_eta_positive Ω ht w

#print axioms ktKahlerEvalTwo_hasFDerivAt
#print axioms ktKahlerEvalTwo_fderiv
#print axioms ktKahlerPrimitiveWedge_exterior_top
#print axioms ktActualOriginalExhibitedComplex_no_smooth_closed_taming

end CannasHarness.Ch17ActualKodairaThurston

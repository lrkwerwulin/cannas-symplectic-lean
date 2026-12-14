import CannasHarness.Chapter17ActualKodairaThurstonKahlerCoverLift
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Genuine θ ∧ Ω on the actual complex covering. The normalized
alternating one-by-two product has coefficient one and preserves the
literal deck action, as verified on all tangent tuples. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000

noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Ch17ActualKodairaThurston

abbrev KTKahlerModelTwo := KTComplex [⋀^Fin 2]→L[ℝ] ℝ
abbrev KTKahlerModelThree := KTComplex [⋀^Fin 3]→L[ℝ] ℝ

def ktKahlerWedgeOneTwo (θ : KTComplex →L[ℝ] ℝ) (A : KTKahlerModelTwo) : KTKahlerModelThree :=
  ContinuousAlternatingMap.alternatizeUncurryFin (θ.smulRight A)

theorem ktKahlerWedgeOneTwo_formula (θ : KTComplex →L[ℝ] ℝ) (A : KTKahlerModelTwo)
    (u v s : KTComplex) :
    ktKahlerWedgeOneTwo θ A ![u,v,s] =
      θ u * A ![v,s] - θ v * A ![u,s] + θ s * A ![u,v] := by
  unfold ktKahlerWedgeOneTwo
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_three]
  have h0 : Fin.removeNth (0:Fin 3) ![u,v,s] = ![v,s] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.removeNth (1:Fin 3) ![u,v,s] = ![u,s] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.removeNth (2:Fin 3) ![u,v,s] = ![u,v] := by
    funext i; fin_cases i <;> rfl
  have hs : (![u,v,s] : Fin 3 → KTComplex) (2 : Fin 3) = s := rfl
  norm_num [h0,h1,h2,hs,ContinuousLinearMap.smulRight_apply,smul_eq_mul]
  ring

theorem ktKahlerWedgeOneTwo_natural (θ : KTComplex →L[ℝ] ℝ) (A : KTKahlerModelTwo)
    (L : KTComplex →L[ℝ] KTComplex) :
    (ktKahlerWedgeOneTwo θ A).compContinuousLinearMap L =
      ktKahlerWedgeOneTwo (θ.comp L) (A.compContinuousLinearMap L) := by
  apply ContinuousAlternatingMap.ext
  intro v
  unfold ktKahlerWedgeOneTwo
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

def ktKahlerPrimitiveWedge (A : KTComplex → KTKahlerModelTwo) (w : KTComplex) : KTKahlerModelThree :=
  ktKahlerWedgeOneTwo (ktPositivePrimitiveCoefficient w) (A w)

def ktKahlerWedgeFixedLeft (θ : KTComplex →L[ℝ] ℝ) :
    KTKahlerModelTwo →L[ℝ] KTKahlerModelThree :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ KTComplex ℝ).comp
    (ContinuousLinearMap.smulRightL ℝ KTComplex KTKahlerModelTwo θ)

theorem ktKahlerWedgeFixedLeft_eval (θ : KTComplex →L[ℝ] ℝ) (A : KTKahlerModelTwo) :
    ktKahlerWedgeFixedLeft θ A = ktKahlerWedgeOneTwo θ A := rfl

theorem ktKahlerPrimitiveWedge_contDiff (A : KTComplex → KTKahlerModelTwo) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (ktKahlerPrimitiveWedge A) := by
  let B := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ KTComplex ℝ
  have he : ktKahlerPrimitiveWedge A = fun w =>
      w.1.re • ktKahlerWedgeFixedLeft ktPositiveZetaIm (A w) -
        ktKahlerWedgeFixedLeft ktPositiveEtaRe (A w) := by
    funext w
    change B ((ktPositivePrimitiveCoefficient w).smulRight (A w)) = _
    have hcoeff : (ktPositivePrimitiveCoefficient w).smulRight (A w) =
        w.1.re • ktPositiveZetaIm.smulRight (A w) - ktPositiveEtaRe.smulRight (A w) := by
      apply ContinuousLinearMap.ext
      intro v
      simp [ktPositivePrimitiveCoefficient,ContinuousLinearMap.smulRight_apply,sub_smul,smul_smul]
    rw [hcoeff,map_sub,map_smul]
    rfl
  have hRe : ContDiff ℝ ∞ (fun w : KTComplex => w.1.re) := ktPositiveZetaRe.contDiff
  rw [he]
  exact (hRe.smul ((ktKahlerWedgeFixedLeft ktPositiveZetaIm).contDiff.comp hA)).sub
    ((ktKahlerWedgeFixedLeft ktPositiveEtaRe).contDiff.comp hA)

theorem ktKahlerPrimitiveWedge_deck (A : KTComplex → KTKahlerModelTwo)
    (hA : ∀ (g : Coordinates) (w : KTComplex),
      (A (ktComplexDeck g w)).compContinuousLinearMap ((ktComplexDeckLinear g).restrictScalars ℝ) = A w)
    (g : Coordinates) (w : KTComplex) :
    (ktKahlerPrimitiveWedge A (ktComplexDeck g w)).compContinuousLinearMap
      ((ktComplexDeckLinear g).restrictScalars ℝ) = ktKahlerPrimitiveWedge A w := by
  unfold ktKahlerPrimitiveWedge
  rw [ktKahlerWedgeOneTwo_natural,ktPositivePrimitiveCoefficient_deck,hA]

#print axioms ktKahlerWedgeOneTwo_formula
#print axioms ktKahlerWedgeOneTwo_natural
#print axioms ktKahlerPrimitiveWedge_contDiff
#print axioms ktKahlerPrimitiveWedge_deck

end CannasHarness.Ch17ActualKodairaThurston

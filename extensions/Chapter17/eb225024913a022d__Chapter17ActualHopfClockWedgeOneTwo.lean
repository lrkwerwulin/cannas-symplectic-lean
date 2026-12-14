import CannasHarness.Chapter17ActualHopfCubeNativeExactPullback
import CannasHarness.Chapter11ActualS3NativeOneTwoWedge
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! A genuine alternating wedge on the actual Hopf clock model.
Use the existing generic topological wedge, with a lossless normed
adapter on the genuine skew slot tensors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

noncomputable section
open scoped Manifold ContDiff BigOperators
open Function

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3NativeTangent

abbrev HopfClockAltOne := HopfClockPlane [⋀^Fin 1]→L[ℝ] ℝ
abbrev HopfClockAltTwo := HopfClockPlane [⋀^Fin 2]→L[ℝ] ℝ
abbrev HopfClockAltThree := HopfClockPlane [⋀^Fin 3]→L[ℝ] ℝ

def hopfClockCovectorToAltOne : HopfClockCovector →L[ℝ] HopfClockAltOne :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=HopfClockPlane) (F:=ℝ)
    (0 : Fin 1)).toLinearIsometry.toContinuousLinearMap

def hopfClockBilinearToAltTwo : HopfClockBilinear →L[ℝ] HopfClockAltTwo :=
  (1 / 2 : ℝ) • ((ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ HopfClockPlane ℝ).comp
    (ContinuousLinearMap.compL ℝ HopfClockPlane HopfClockCovector HopfClockAltOne hopfClockCovectorToAltOne))

theorem hopfClockBilinearToAltTwo_slots (B : HopfClockBilinear) (u v : HopfClockPlane) :
    hopfClockBilinearToAltTwo B ![u,v] = (1/2:ℝ)*(B u v - B v u) := by
  have h₀ : Fin.removeNth (0:Fin 2) ![u,v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h₁ : Fin.removeNth (1:Fin 2) ![u,v] = ![u] := by
    funext i
    fin_cases i
    rfl
  change ((1/2:ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    (hopfClockCovectorToAltOne.comp B)) ![u,v] = _
  rw [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  norm_num [h₀,h₁]
  change B u v + -B v u = _
  ring

theorem hopfClockBilinearToAltTwo_preserves_skew_slots (B : HopfClockBilinear)
    (hB : ∀ u v, B u v = -B v u) (u v : HopfClockPlane) :
    hopfClockBilinearToAltTwo B ![u,v] = B u v := by
  rw [hopfClockBilinearToAltTwo_slots]
  linarith only [hB u v]

def hopfClockOneWedgeTwo (A : HopfClockPlane → HopfClockCovector)
    (C : HopfClockPlane → HopfClockBilinear) (p : HopfClockPlane) : HopfClockAltThree :=
  actualTopologicalWedgeOneTwo (A p) (hopfClockBilinearToAltTwo (C p))

theorem hopfClockOneWedgeTwo_slots (A : HopfClockPlane → HopfClockCovector)
    (C : HopfClockPlane → HopfClockBilinear) (p u v w : HopfClockPlane)
    (hC : ∀ x y, C p x y = -C p y x) :
    hopfClockOneWedgeTwo A C p ![u,v,w] =
      A p u * C p v w - A p v * C p u w + A p w * C p u v := by
  have h₀ : Fin.removeNth (0:Fin 3) ![u,v,w] = ![v,w] := by funext i; fin_cases i <;> rfl
  have h₁ : Fin.removeNth (1:Fin 3) ![u,v,w] = ![u,w] := by funext i; fin_cases i <;> rfl
  have h₂ : Fin.removeNth (2:Fin 3) ![u,v,w] = ![u,v] := by funext i; fin_cases i <;> rfl
  have hw : (![u,v,w] : Fin 3 → HopfClockPlane) (2 : Fin 3) = w := rfl
  rw [hopfClockOneWedgeTwo,actual_topological_wedge_one_two_omitted_slots,Fin.sum_univ_three]
  norm_num [h₀,h₁,h₂,hw,hopfClockBilinearToAltTwo_preserves_skew_slots (C p) hC]
  ring

theorem hopfClockTopologicalWedge_matches_normed (l : HopfClockCovector) (C : HopfClockAltTwo) :
    actualTopologicalWedgeOneTwo l C = ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight C) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [actual_topological_wedge_one_two_omitted_slots, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [zsmul_eq_mul,smul_eq_mul,ContinuousLinearMap.smulRight_apply]

theorem hopfClockOneWedgeTwo_contDiff (A : HopfClockPlane → HopfClockCovector)
    (C : HopfClockPlane → HopfClockBilinear)
    (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C) :
    ContDiff ℝ ∞ (hopfClockOneWedgeTwo A C) := by
  let K : (HopfClockPlane →L[ℝ] HopfClockAltTwo) →L[ℝ] HopfClockAltThree :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=2) ℝ HopfClockPlane ℝ
  have hCM : ContDiff ℝ ∞ (hopfClockBilinearToAltTwo : HopfClockBilinear → HopfClockAltTwo) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfClockBilinear) (F:=HopfClockAltTwo)
      (n:=∞) hopfClockBilinearToAltTwo
  have hC₀ : ContDiff ℝ ∞ (fun p => hopfClockBilinearToAltTwo (C p)) := hCM.comp hC
  have hK : ContDiff ℝ ∞ (K : (HopfClockPlane →L[ℝ] HopfClockAltTwo) → HopfClockAltThree) :=
    ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=HopfClockPlane →L[ℝ] HopfClockAltTwo)
      (F:=HopfClockAltThree) (n:=∞) K
  have h : ContDiff ℝ ∞ (fun p => K ((A p).smulRight (hopfClockBilinearToAltTwo (C p)))) :=
    hK.comp (hA.smulRight hC₀)
  have he : hopfClockOneWedgeTwo A C = fun p => K ((A p).smulRight (hopfClockBilinearToAltTwo (C p))) := by
    funext p
    exact hopfClockTopologicalWedge_matches_normed (A p) (hopfClockBilinearToAltTwo (C p))
  rwa [he]

#print axioms hopfClockBilinearToAltTwo_slots
#print axioms hopfClockBilinearToAltTwo_preserves_skew_slots
#print axioms hopfClockOneWedgeTwo_slots
#print axioms hopfClockTopologicalWedge_matches_normed
#print axioms hopfClockOneWedgeTwo_contDiff

end CannasHarness.Ch17ActualHopf

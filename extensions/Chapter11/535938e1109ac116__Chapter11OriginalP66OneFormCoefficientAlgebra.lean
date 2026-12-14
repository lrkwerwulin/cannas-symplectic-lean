import CannasHarness.Chapter11OriginalVolume3PullbackJets
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Ring

/-! Genuine Euclidean 1-forms of the form A(x)dy+B(x)dz and their
exterior derivatives. The wedge of a covector and a contracted
standard volume is verified on the actual signed coordinate frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open scoped BigOperators ContDiff
namespace CannasHarness.Smooth.Ch11OriginalPositiveCoordinate
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

abbrev One3 := X3 [⋀^Fin 1]→L[ℝ] ℝ

def coord (i : Fin 3) : X3 →L[ℝ] ℝ := ContinuousLinearMap.proj i

def asActualOne3 : (X3 →L[ℝ] ℝ) →L[ℝ] One3 :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
    (X3 →L[ℝ] ℝ) ≃ₗᵢ[ℝ] One3).toContinuousLinearEquiv.toContinuousLinearMap

def evalActualOne3 (A : One3) (w : X3) : ℝ := A (fun _ => w)

def yzCovector (a b : ℝ → ℝ) (p : X3) : X3 →L[ℝ] ℝ :=
  a (p 0) • coord 1 + b (p 0) • coord 2

def yzOneForm (a b : ℝ → ℝ) (p : X3) : One3 := asActualOne3 (yzCovector a b p)

def actualExteriorOne3 (η : X3 → One3) (p : X3) : Two3 :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ η p)

def actualWedgeOneTwo3 (l : X3 →L[ℝ] ℝ) (B : Two3) : Top3 :=
  ContinuousAlternatingMap.alternatizeUncurryFin (l.smulRight B)

theorem actual_yz_one3_value (a b : ℝ → ℝ) (p w : X3) :
    evalActualOne3 (yzOneForm a b p) w = a (p 0) * w 1 + b (p 0) * w 2 := rfl

theorem actual_yz_one3_smooth (a b : ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (yzOneForm a b) := by
  have hx : ContDiff ℝ ∞ (fun p : X3 => p 0) := (coord 0).contDiff
  have hA : ContDiff ℝ ∞ (fun p : X3 => a (p 0) • coord 1) :=
    (ha.comp hx).smul contDiff_const
  have hB : ContDiff ℝ ∞ (fun p : X3 => b (p 0) • coord 2) :=
    (hb.comp hx).smul contDiff_const
  exact asActualOne3.contDiff.comp (hA.add hB)

theorem actual_yz_exterior3_signed_formula
    (a b : ℝ → ℝ) (p : X3) {a' b' : ℝ}
    (ha : HasDerivAt a a' (p 0)) (hb : HasDerivAt b b' (p 0))
    (u : Fin 2 → X3) :
    actualExteriorOne3 (yzOneForm a b) p u =
      a' * (u 0 0 * u 1 1 - u 1 0 * u 0 1) +
      b' * (u 0 0 * u 1 2 - u 1 0 * u 0 2) := by
  let C : X3 →L[ℝ] (X3 →L[ℝ] ℝ) :=
    (a' • coord 0).smulRight (coord 1) + (b' • coord 0).smulRight (coord 2)
  have hA : HasFDerivAt (fun q => a (q 0)) (a' • coord 0) p :=
    ha.comp_hasFDerivAt p (coord 0).hasFDerivAt
  have hB : HasFDerivAt (fun q => b (q 0)) (b' • coord 0) p :=
    hb.comp_hasFDerivAt p (coord 0).hasFDerivAt
  have hR : HasFDerivAt (yzCovector a b) C p := by
    have h := HasFDerivAt.add (hA.smul (hasFDerivAt_const (coord 1) p))
      (hB.smul (hasFDerivAt_const (coord 2) p))
    change HasFDerivAt (((fun q : X3 => a (q 0)) • fun _ => coord 1) +
      (fun q : X3 => b (q 0)) • fun _ => coord 2) C p
    simpa only [C,smul_zero,zero_add] using h
  have hD : HasFDerivAt (yzOneForm a b) (asActualOne3.comp C) p :=
    asActualOne3.hasFDerivAt.comp p hR
  have h0 : (Fin.removeNth (0 : Fin 2) u) 0 = u 1 := rfl
  have h1 : (Fin.removeNth (1 : Fin 2) u) 0 = u 0 := rfl
  have he (w : X3) (m : Fin 1 → X3) :
      (asActualOne3.comp C) w m = C w (m 0) := rfl
  rw [actualExteriorOne3,hD.fderiv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two]
  rw [he,he,h0,h1]
  change (1 : ℤ) • C (u 0) (u 1) + (-1 : ℤ) • C (u 1) (u 0) = _
  simp only [C,add_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul,
    coord,ContinuousLinearMap.proj_apply,one_zsmul,neg_zsmul]
  ring

theorem actual_wedge_with_true_left_contraction_volume3
    (l : X3 →L[ℝ] ℝ) (w : X3) :
    actualWedgeOneTwo3 l (actualStandard3Volume.curryLeft w) = l w • actualStandard3Volume := by
  have hB : (∑ i : Fin 3, w i • coordinateBasis3 i) = w := by
    simpa only [coordinateBasis3,Pi.basisFun_repr] using coordinateBasis3.sum_repr w
  have hSum : (∑ i : Fin 3, l (coordinateBasis3 i) * w i) = l w := by
    calc
      _ = l (∑ i : Fin 3, w i • coordinateBasis3 i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,smul_eq_mul,mul_comm]
      _ = l w := congrArg l hB
  have hEv : actualWedgeOneTwo3 l (actualStandard3Volume.curryLeft w) coordinateBasis3 = l w := by
    rw [actualWedgeOneTwo3,ContinuousAlternatingMap.alternatizeUncurryFin_apply,← hSum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,zsmul_eq_mul,
      Int.cast_pow,Int.cast_neg,Int.cast_one]
    rw [← actual_left_contraction3_signed_omitted_basis w i]
    ring
  exact (actual_top3_form_eq_coefficient_times_standard_volume _).trans
    (congrArg (fun r : ℝ => r • actualStandard3Volume) hEv)

#print axioms actual_yz_one3_value
#print axioms actual_yz_one3_smooth
#print axioms actual_yz_exterior3_signed_formula
#print axioms actual_wedge_with_true_left_contraction_volume3
end CannasHarness.Smooth.Ch11OriginalPositiveCoordinate

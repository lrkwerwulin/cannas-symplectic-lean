import CannasHarness.Chapter28ActualStockHaarSliceMetric
import CannasHarness.Chapter28ActualSymplecticMetricSkew
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.RawActualStockHaarSliceMetric
open CannasHarness.Chapter28ActualStockHaarSliceMetric
open CannasHarness.Chapter28ActualSymplecticMetricSkew

private abbrev T := Unit→Circle
private def rawRotEnd : T→*(ℂ→L[ℝ]ℂ) where
  toFun a := ContinuousLinearMap.mul ℝ ℂ (a ():ℂ)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change (1:ℂ)*x=x
    exact one_mul _
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    change ((a ()*b ():Circle):ℂ)*x=(a ():ℂ)*((b ():ℂ)*x)
    rw [Circle.coe_mul,mul_assoc]

private def rawRot (a:T) : ℂ≃L[ℝ]ℂ :=
  ContinuousLinearEquiv.ofUnit
    { val := rawRotEnd a
      inv := rawRotEnd a⁻¹
      val_inv := by rw [←map_mul,mul_inv_cancel,map_one]
      inv_val := by rw [←map_mul,inv_mul_cancel,map_one] }

private def rawRep : T→*(ℂ≃L[ℝ]ℂ) where
  toFun := rawRot
  map_one' := by
    ext z
    change rawRotEnd 1 z=z
    rw [map_one]
    rfl
  map_mul' a b := by
    ext z
    change rawRotEnd (a*b) z=rawRotEnd a (rawRotEnd b z)
    rw [map_mul]
    rfl

private theorem rawRepContinuous : Continuous (fun t:T↦(rawRep t).toContinuousLinearMap) := by
  change Continuous (fun t:T↦ContinuousLinearMap.mul ℝ ℂ (t ():ℂ))
  have h : Continuous (fun t:T↦(t ():ℂ)) :=
    (show Continuous (fun a:Circle↦(a:ℂ)) from continuous_subtype_val).comp
      (show Continuous (fun t:T↦t ()) from continuous_apply ())
  exact (ContinuousLinearMap.mul ℝ ℂ).continuous.comp h

private def rawBaseValue (z w:ℂ) : ℝ := 3*z.re*w.re+z.im*w.im
private def rawBase : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ rawBaseValue
    (by intro a b c; simp [rawBaseValue]; ring)
    (by intro a b c; simp [rawBaseValue,smul_eq_mul]; ring)
    (by intro a b c; simp [rawBaseValue]; ring)
    (by intro a b c; simp [rawBaseValue,smul_eq_mul]; ring)

private theorem rawBaseSym (z w:ℂ) : rawBase z w=rawBase w z := by
  change rawBaseValue z w=rawBaseValue w z
  simp [rawBaseValue]
  ring

private theorem rawBasePos (z:ℂ) (hz:z≠0) : 0<rawBase z z := by
  change 0<3*z.re*z.re+z.im*z.im
  by_cases he:z.re=0
  · have hi : z.im≠0 := fun h↦hz (Complex.ext he h)
    nlinarith [sq_pos_of_ne_zero hi]
  · nlinarith [sq_pos_of_ne_zero he,sq_nonneg z.im]

/-- The actual circle phase sends the anisotropic raw metric with
diagonal 3,1 to an invariant Haar metric having equal actual axis
values and vanishing cross term. -/
theorem raw_actual_circle_Haar_removes_axis_defect :
    let g := actualStockHaarSliceMetric rawRep rawRepContinuous rawBase
    rawBase 1 1=3 ∧ rawBase Complex.I Complex.I=1 ∧
      g 1 1=g Complex.I Complex.I ∧ g 1 Complex.I=0 ∧ 0<g 1 1 := by
  let g := actualStockHaarSliceMetric rawRep rawRepContinuous rawBase
  obtain ⟨hS,hP,hInv⟩ := actualStockHaarSliceMetric_properties rawRep rawRepContinuous rawBase
    rawBaseSym rawBasePos
  let iPhase : T := fun _↦⟨Complex.I,mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have e (z:ℂ) : rawRep iPhase z=Complex.I*z := rfl
  have he := hInv iPhase 1 1
  change g (rawRep iPhase 1) (rawRep iPhase 1)=g 1 1 at he
  rw [e,mul_one] at he
  have hc := hInv iPhase 1 Complex.I
  change g (rawRep iPhase 1) (rawRep iPhase Complex.I)=g 1 Complex.I at hc
  rw [e,e,mul_one,Complex.I_mul_I,map_neg,hS Complex.I 1] at hc
  refine ⟨?_,?_,he.symm,?_,hP 1 one_ne_zero⟩
  · change rawBaseValue 1 1=3
    norm_num [rawBaseValue]
  · change rawBaseValue Complex.I Complex.I=1
    norm_num [rawBaseValue]
  · linarith

private abbrev X := ℝ × ℝ
private def rawGValue (x y:X) : ℝ := x.1*y.1+2*x.2*y.2
private def rawBValue (x y:X) : ℝ := x.1*y.2-x.2*y.1
private def rawG : BilinForm ℝ X := LinearMap.mk₂ ℝ rawGValue
  (by intros; simp [rawGValue]; ring)
  (by intros; simp [rawGValue,smul_eq_mul]; ring)
  (by intros; simp [rawGValue]; ring)
  (by intros; simp [rawGValue,smul_eq_mul]; ring)
private def rawB : BilinForm ℝ X := LinearMap.mk₂ ℝ rawBValue
  (by intros; simp [rawBValue]; ring)
  (by intros; simp [rawBValue,smul_eq_mul]; ring)
  (by intros; simp [rawBValue]; ring)
  (by intros; simp [rawBValue,smul_eq_mul]; ring)

private theorem rawGPos (x:X) (hx:x≠0) : 0<rawG x x := by
  change 0<x.1*x.1+2*x.2*x.2
  by_cases he:x.1=0
  · have hi : x.2≠0 := fun h↦hx (Prod.ext he h)
    nlinarith [sq_pos_of_ne_zero hi]
  · nlinarith [sq_pos_of_ne_zero he,sq_nonneg x.2]

/-- The raised skew operator is positively oriented in the first
slot and its actual negative square is nontrivially normalized. -/
theorem raw_actual_raised_sign_and_half_square (x:X) :
    let A := actualMetricSkewOperator rawG rawB (actualPositiveMetric_nondegenerate rawG rawGPos)
    A x=(-x.2,x.1/2) ∧ actualSkewPositiveSquare A x=(1/2:ℝ) • x := by
  let h := actualPositiveMetric_nondegenerate rawG rawGPos
  let A := actualMetricSkewOperator rawG rawB h
  have hA (v:X) : A v=(-v.2,v.1/2) := by
    apply Prod.ext
    · have he := actualMetricSkewOperator_eval rawG rawB h v (1,0)
      change rawGValue (A v) (1,0)=rawBValue v (1,0) at he
      simpa [rawGValue,rawBValue] using he
    · have he := actualMetricSkewOperator_eval rawG rawB h v (0,1)
      change rawGValue (A v) (0,1)=rawBValue v (0,1) at he
      simp [rawGValue,rawBValue] at he
      change (A v).2=v.1/2
      linarith
  refine ⟨hA x,?_⟩
  change -(A (A x))=(1/2:ℝ) • x
  rw [hA (A x),hA x]
  apply Prod.ext
  · change -(-(x.1/2))=(1/2:ℝ)*x.1
    ring
  · change -((-x.2)/2)=(1/2:ℝ)*x.2
    ring

#print axioms raw_actual_circle_Haar_removes_axis_defect
#print axioms raw_actual_raised_sign_and_half_square
end CannasHarness.RawActualStockHaarSliceMetric

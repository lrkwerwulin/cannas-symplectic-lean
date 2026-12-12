import CannasHarness.Chapter09MetricNormalProjector
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch08CoisotropicRelativeAlgebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Pairing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] StrongDual ℝ E

def dualPre (P : E →L[ℝ] E) : StrongDual ℝ E →L[ℝ] StrongDual ℝ E :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip P

def crossAdjust (A B : Pairing E) (P : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + B.inverse.comp
    ((dualPre P).comp ((A-B).comp (ContinuousLinearMap.id ℝ E-P)))

def residual (A B : Pairing E) (P : E →L[ℝ] E) : Pairing E :=
  A - (dualPre (crossAdjust A B P)).comp (B.comp (crossAdjust A B P))

def halfCorrection (A B : Pairing E) (P : E →L[ℝ] E) : E →L[ℝ] E :=
  (1/2 : ℝ) • A.inverse.comp (residual A B P)

def relativeMap (A B : Pairing E) (P : E →L[ℝ] E) : E →L[ℝ] E :=
  crossAdjust A B P + halfCorrection A B P

theorem crossAdjust_eval (A B : Pairing E) (P : E →L[ℝ] E)
    (hB : B.IsInvertible) (x y : E) :
    B (crossAdjust A B P x) y = B x y + (A-B) (x-P x) (P y) := by
  change B (x+B.inverse (((A-B) (x-P x)).comp P)) y = _
  rw [map_add,add_apply,hB.self_apply_inverse]
  rfl

theorem crossAdjust_fixed (A B : Pairing E) (P : E →L[ℝ] E) (x : E) (hx : P x=x) :
    crossAdjust A B P x=x := by
  change x+B.inverse (((A-B) (x-P x)).comp P)=x
  rw [hx,sub_self,map_zero]
  simp only [ContinuousLinearMap.zero_comp,map_zero,add_zero]

theorem residual_skew (A B : Pairing E) (P : E →L[ℝ] E)
    (hA : ∀ u v : E,A u v = -A v u) (hB : ∀ u v : E,B u v = -B v u) (x y : E) :
    residual A B P x y = -residual A B P y x := by
  change A x y-B (crossAdjust A B P x) (crossAdjust A B P y)=
    -(A y x-B (crossAdjust A B P y) (crossAdjust A B P x))
  rw [hA x y,hB (crossAdjust A B P x) (crossAdjust A B P y)]
  ring

section RelativeSubspace
variable (A B : Pairing E) (P : E →L[ℝ] E) (T : Submodule ℝ E)
  (hAi : A.IsInvertible) (hBi : B.IsInvertible)
  (hAsk : ∀ u v : E,A u v = -A v u) (hBsk : ∀ u v : E,B u v = -B v u)
  (hP : ∀ x : E,P x∈T) (hPt : ∀ x∈T,P x=x)
  (hres : ∀ u∈T,∀ v∈T,A u v=B u v)
  (hco : ∀ u : E,(∀ v∈T,A u v=0)→u∈T)
include hBi hP hPt hres in
theorem crossAdjust_tangent (x t : E) (ht : t∈T) : B (crossAdjust A B P x) t=A x t := by
  rw [crossAdjust_eval A B P hBi,hPt t ht]
  simp only [map_sub,sub_apply]
  rw [hres (P x) (hP x) t ht]
  ring

include hBi hP hPt hres in
theorem residual_zero_right (x t : E) (ht : t∈T) : residual A B P x t=0 := by
  change A x t-B (crossAdjust A B P x) (crossAdjust A B P t)=0
  rw [crossAdjust_fixed A B P t (hPt t ht),crossAdjust_tangent A B P T hBi hP hPt hres x t ht,sub_self]

include hBi hAsk hBsk hP hPt hres in
theorem residual_zero_left (t y : E) (ht : t∈T) : residual A B P t y=0 := by
  rw [residual_skew A B P hAsk hBsk,residual_zero_right A B P T hBi hP hPt hres y t ht,neg_zero]

include hAi in
theorem halfCorrection_pair (x y : E) : A (halfCorrection A B P x) y=(1/2:ℝ)*residual A B P x y := by
  change A ((1/2:ℝ) • A.inverse (residual A B P x)) y = _
  rw [map_smul,smul_apply,hAi.self_apply_inverse,smul_eq_mul]

include hAi hBi hP hPt hres hco in
theorem halfCorrection_mem (x : E) : halfCorrection A B P x∈T := by
  apply hco
  intro t ht
  rw [halfCorrection_pair A B P hAi,residual_zero_right A B P T hBi hP hPt hres x t ht,mul_zero]

include hBi hAsk hBsk hP hPt hres in
theorem halfCorrection_zero (t : E) (ht : t∈T) : halfCorrection A B P t=0 := by
  have h : residual A B P t=0 := by
    ext y
    exact residual_zero_left A B P T hBi hAsk hBsk hP hPt hres t y ht
  change (1/2:ℝ) • A.inverse (residual A B P t)=0
  rw [h,map_zero,smul_zero]

include hBi hAsk hBsk hP hPt hres in
theorem relativeMap_fixed (t : E) (ht : t∈T) : relativeMap A B P t=t := by
  change crossAdjust A B P t+halfCorrection A B P t=t
  rw [crossAdjust_fixed A B P t (hPt t ht),halfCorrection_zero A B P T hBi hAsk hBsk hP hPt hres t ht,add_zero]

include hAi hBi hAsk hBsk hP hPt hres hco in
/-- Actual relative symplectic extension of the identity on a COISOTROPIC
subspace. The extension is an explicit inverse-pairing operator, not a
chosen partial-isometry extension or a supplied linear equivalence. -/
theorem relativeMap_preserves (x y : E) :
    B (relativeMap A B P x) (relativeMap A B P y)=A x y := by
  let R := crossAdjust A B P
  let C := halfCorrection A B P
  have hCx : C x∈T := halfCorrection_mem A B P T hAi hBi hP hPt hres hco x
  have hCy : C y∈T := halfCorrection_mem A B P T hAi hBi hP hPt hres hco y
  have hCR : B (C x) (R y)=(1/2:ℝ)*residual A B P x y := by
    rw [hBsk, crossAdjust_tangent A B P T hBi hP hPt hres y (C x) hCx]
    rw [hAsk y (C x),neg_neg]
    exact halfCorrection_pair A B P hAi x y
  have hRC : B (R x) (C y)=(1/2:ℝ)*residual A B P x y := by
    rw [crossAdjust_tangent A B P T hBi hP hPt hres x (C y) hCy,hAsk]
    rw [halfCorrection_pair A B P hAi y x,residual_skew A B P hAsk hBsk y x]
    ring
  have hCC : B (C x) (C y)=0 := by
    rw [←hres (C x) hCx (C y) hCy,halfCorrection_pair A B P hAi x (C y)]
    rw [residual_zero_right A B P T hBi hP hPt hres x (C y) hCy,mul_zero]
  change B (R x+C x) (R y+C y)=A x y
  simp only [map_add,add_apply]
  rw [hCR,hRC,hCC]
  have hd : residual A B P x y=A x y-B (R x) (R y) := rfl
  rw [hd]
  ring

end RelativeSubspace
#print axioms crossAdjust_eval
#print axioms crossAdjust_fixed
#print axioms residual_skew
#print axioms crossAdjust_tangent
#print axioms residual_zero_right
#print axioms residual_zero_left
#print axioms halfCorrection_pair
#print axioms halfCorrection_mem
#print axioms halfCorrection_zero
#print axioms relativeMap_fixed
#print axioms relativeMap_preserves
end CannasHarness.Smooth.Ch08CoisotropicRelativeAlgebra

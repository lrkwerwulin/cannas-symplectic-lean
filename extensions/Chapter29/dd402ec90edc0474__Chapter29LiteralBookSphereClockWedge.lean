import CannasHarness.Chapter29LiteralBookSphereBandClockJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookSphereClockWedge
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNativeArea
open CannasHarness.Chapter29LiteralBookSphereBandClockJets

local notation "I₂" => 𝓘(ℝ,ℂ)
local notation "IE" => 𝓘(ℝ,ℝ×ℝ)
local instance : ChartedSpace ℂ BookRoundSphere := bookRoundSphereChartedSpace

private theorem update_second (x y z : ℂ) :
    Function.update ![x,y] (1 : Fin 2) z = ![x,z] := by
  funext i
  fin_cases i <;> simp [Function.update]

private theorem area_left_add (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (x y z : ℂ) :
    A ![x+y,z] = A ![x,z] + A ![y,z] :=
  A.map_vecCons_add ![z] x y

private theorem area_left_smul (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : ℝ) (x z : ℂ) :
    A ![a • x,z] = a * A ![x,z] :=
  A.map_vecCons_smul ![z] a x

private theorem area_right_add (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (x y z : ℂ) :
    A ![x,y+z] = A ![x,y] + A ![x,z] := by
  simpa only [update_second] using A.map_update_add ![x,0] (1 : Fin 2) y z

private theorem area_right_smul (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (a : ℝ) (x z : ℂ) :
    A ![x,a • z] = a * A ![x,z] := by
  simpa only [update_second,smul_eq_mul] using A.map_update_smul ![x,0] (1 : Fin 2) a z

private theorem area_diag (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (x : ℂ) :
    A ![x,x] = 0 :=
  A.map_eq_zero_of_eq ![x,x] (i := 0) (j := 1) rfl (by decide)

private theorem area_swap (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (x y : ℂ) :
    A ![y,x] = -(A ![x,y]) := by
  have h := area_diag A (x+y)
  rw [area_left_add A x y (x+y),area_right_add A x x y,area_right_add A y x y,
    area_diag A x,area_diag A y] at h
  linarith

private theorem clock_linear_expand (L : (ℝ×ℝ) →L[ℝ] ℂ) (v : ℝ × ℝ) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  have hv : v = v.1 • ((1,0) : ℝ×ℝ) + v.2 • ((0,1) : ℝ×ℝ) := by
    apply Prod.ext <;> simp
  calc
    L v = L (v.1 • ((1,0) : ℝ×ℝ) + v.2 • ((0,1) : ℝ×ℝ)) := congrArg L hv
    _ = _ := by rw [map_add,map_smul,map_smul]

private theorem clock_paired_basis (A : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (L : (ℝ×ℝ) →L[ℝ] ℂ)
    (h : A ![L (1,0),L (0,1)] = 1) (v w : ℝ × ℝ) :
    A ![L v,L w] = v.1*w.2 - v.2*w.1 := by
  have hswap : A ![L (0,1),L (1,0)] = -1 := (area_swap A _ _).trans (congrArg Neg.neg h)
  rw [clock_linear_expand L v,clock_linear_expand L w]
  simp only [area_left_add,area_right_add,area_left_smul,area_right_smul,
    area_diag,h,hswap,mul_zero,mul_one,zero_add,add_zero]
  ring

/-- The actual normalized native two-form pulls back to the signed
clock wedge: time first, height second. The clock has period one. -/
theorem bookLiteralSphereClock_pullback_dtheta_wedge_dh (q : ℝ×ℝ) (hq : q ∈ bookLiteralClockDomain)
    (v w : ℝ×ℝ) :
    bookSphereNativeAuthorArea (bookLiteralSphereClock q)
      ![mfderiv IE I₂ bookLiteralSphereClock q v,mfderiv IE I₂ bookLiteralSphereClock q w] =
      v.1*w.2 - v.2*w.1 :=
  clock_paired_basis (bookSphereNativeAuthorArea (bookLiteralSphereClock q)).toAlternatingMap
    (mfderiv IE I₂ bookLiteralSphereClock q) (bookLiteralSphereClock_pairing_one q hq) v w

#print axioms bookLiteralSphereClock_pullback_dtheta_wedge_dh
end CannasHarness.Chapter29LiteralBookSphereClockWedge


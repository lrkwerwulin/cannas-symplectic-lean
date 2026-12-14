import CannasHarness.Chapter16ActualHW12CP1AffineFSCoordinate

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CannasHarness.Ch16HW12Log CannasHarness.Ch16ActualPotential
local notation "V" => Fin 1 → ℂ

/-- The original density and the original normalization checked together
on every two actual real tangent directions in this affine chart. -/
theorem raw_HW12_5_CP1_FS_zero_pivot_affine_coordinate (z u v : V) :
    (hw12ActualAmbientFS z ![u,v] =
      ((u 0).re * (v 0).im - (u 0).im * (v 0).re) /
      ((z 0).re ^ 2 + (z 0).im ^ 2 + 1) ^ 2) ∧
    (hw12ActualAmbientFS z ![u,v] : ℂ) =
      (Complex.I / 2) *
        potentialTruePartialDbarValue (fun w : V => Real.log (Complex.normSq (w 0) + 1)) z u v := by
  refine ⟨hw12CP1FS_eval z u v,?_⟩
  have h : hw12OriginalAffinePotential (n:=0) =
      (fun w : V => Real.log (Complex.normSq (w 0) + 1)) := by
    funext w
    rw [hw12OriginalAffinePotential,hw12OriginalAffineSquareSum,Fin.sum_univ_one]
  rw [← h]
  exact hw12ActualAmbientFS_original_normalization z u v

/-- In particular the ordered x,y frame has coefficient one at its
origin, visibly excluding either a factor of 2 or a sign change. -/
theorem raw_HW12_5_affine_FS_origin_orientation :
    hw12ActualAmbientFS (0 : V) ![(fun _ => (1:ℂ)),(fun _ => Complex.I)] = 1 := by
  rw [hw12CP1FS_eval]
  change ((1 : ℂ).re * Complex.I.im - (1 : ℂ).im * Complex.I.re) /
    ((0 : ℂ).re^2 + (0 : ℂ).im^2 + 1)^2 = 1
  norm_num

#print axioms raw_HW12_5_CP1_FS_zero_pivot_affine_coordinate
#print axioms raw_HW12_5_affine_FS_origin_orientation

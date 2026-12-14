import CannasHarness.Chapter17ActualHopfSphereCubeCoordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! True interior derivative of the north readout of the compactified
sphere cube. Its determinant is strictly positive throughout the
entire open cube. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo

def HopfSpatialOpenCube : Set X3 := {x | ∀ i, -1 < x i ∧ x i < 1}

theorem hopfCubeFactor_pos {x : X3} (hx : x ∈ HopfSpatialOpenCube) (i : Fin 3) :
    0 < hopfCubeFactor i x := by
  have hi := hx i
  have hm : 0 < (1-x i)*(1+x i) := mul_pos (by linarith only [hi.2]) (by linarith only [hi.1])
  unfold hopfCubeFactor
  linarith only [hm]

theorem hopfCubePhi_pos {x : X3} (hx : x ∈ HopfSpatialOpenCube) :
    0 < hopfCubePhi x :=
  mul_pos (mul_pos (hopfCubeFactor_pos hx 0) (hopfCubeFactor_pos hx 1)) (hopfCubeFactor_pos hx 2)

def hopfCubeFactorJet (i : Fin 3) (x : X3) : X3 →L[ℝ] ℝ :=
  -((2*x i) • ContinuousLinearMap.proj i)

theorem hopfCubeFactor_hasFDerivAt (i : Fin 3) (x : X3) :
    HasFDerivAt (hopfCubeFactor i) (hopfCubeFactorJet i x) x := by
  have h := (ContinuousLinearMap.proj i : X3 →L[ℝ] ℝ).hasFDerivAt (x := x)
  change HasFDerivAt (fun y : X3 => y i) (ContinuousLinearMap.proj i) x at h
  unfold hopfCubeFactor hopfCubeFactorJet
  simpa only [Nat.reduceSub,pow_one,two_nsmul,two_mul] using (h.pow 2).const_sub 1

def hopfCubePhiJet (x : X3) : X3 →L[ℝ] ℝ :=
  (hopfCubeFactor 0 x * hopfCubeFactor 1 x) • hopfCubeFactorJet 2 x +
  hopfCubeFactor 2 x •
    (hopfCubeFactor 0 x • hopfCubeFactorJet 1 x + hopfCubeFactor 1 x • hopfCubeFactorJet 0 x)

theorem hopfCubePhi_hasFDerivAt (x : X3) :
    HasFDerivAt hopfCubePhi (hopfCubePhiJet x) x :=
  ((hopfCubeFactor_hasFDerivAt 0 x).mul (hopfCubeFactor_hasFDerivAt 1 x)).mul
    (hopfCubeFactor_hasFDerivAt 2 x)

theorem hopfCubeFactorJet_radial_nonpos (x : X3) (i : Fin 3) :
    hopfCubeFactorJet i x x ≤ 0 := by
  simp only [hopfCubeFactorJet,neg_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  nlinarith only [sq_nonneg (x i)]

theorem hopfCubePhiJet_radial_nonpos {x : X3} (hx : x ∈ HopfSpatialOpenCube) :
    hopfCubePhiJet x x ≤ 0 := by
  simp only [hopfCubePhiJet,smul_apply,add_apply,smul_eq_mul]
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hopfCubeFactor_pos hx 0).le (hopfCubeFactor_pos hx 1).le)
      (hopfCubeFactorJet_radial_nonpos x 2))
    (mul_nonpos_of_nonneg_of_nonpos (hopfCubeFactor_pos hx 2).le
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hopfCubeFactor_pos hx 0).le
        (hopfCubeFactorJet_radial_nonpos x 1))
        (mul_nonpos_of_nonneg_of_nonpos (hopfCubeFactor_pos hx 1).le
          (hopfCubeFactorJet_radial_nonpos x 0))))

def hopfCubeNorthJet (x : X3) : X3 →L[ℝ] X3 :=
  (hopfCubePhi x)⁻¹ • ContinuousLinearMap.id ℝ X3 +
    ((-(hopfCubePhi x ^ 2)⁻¹) • hopfCubePhiJet x).smulRight x

theorem hopfCubeNorthCoordinate_hasFDerivAt {x : X3} (hφ : hopfCubePhi x ≠ 0) :
    HasFDerivAt hopfCubeNorthCoordinate (hopfCubeNorthJet x) x := by
  have hinv := (hasDerivAt_inv hφ).comp_hasFDerivAt x (hopfCubePhi_hasFDerivAt x)
  exact hinv.smul (hasFDerivAt_id x)

theorem hopfCubeNorthJet_slots (x v : X3) (i : Fin 3) :
    hopfCubeNorthJet x v i = (hopfCubePhi x)⁻¹ * v i -
      (hopfCubePhiJet x v / (hopfCubePhi x)^2) * x i := by
  simp only [hopfCubeNorthJet,add_apply,smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,div_eq_mul_inv]
  ring

private theorem hopfCubeNorthJet_zero_kernel
    {x : X3} (hx : x ∈ HopfSpatialOpenCube) (v : X3) (h : hopfCubeNorthJet x v = 0) :
    v = 0 := by
  have hφ := hopfCubePhi_pos hx
  have hX := hopfCubePhiJet_radial_nonpos hx
  let a := hopfCubePhiJet x v / hopfCubePhi x
  have hv : v = a • x := by
    funext i
    have hi : (hopfCubePhi x)⁻¹ * v i -
        (hopfCubePhiJet x v / (hopfCubePhi x)^2) * x i = 0 := by
      rw [←hopfCubeNorthJet_slots, h]
      rfl
    change v i = a*x i
    calc
      _ = hopfCubePhi x * ((hopfCubePhi x)⁻¹ * v i) := by field_simp
      _ = hopfCubePhi x * ((hopfCubePhiJet x v / (hopfCubePhi x)^2)*x i) :=
        congrArg (fun z : ℝ => hopfCubePhi x * z) (sub_eq_zero.mp hi)
      _ = _ := by dsimp [a]; field_simp
  have hA : a * hopfCubePhi x = hopfCubePhiJet x v := div_mul_cancel₀ _ hφ.ne'
  have hB : hopfCubePhiJet x v = a * hopfCubePhiJet x x :=
    congrArg (fun z : X3 => hopfCubePhiJet x z) hv |>.trans
      (map_smul (hopfCubePhiJet x) a x)
  have hm : a * (hopfCubePhi x - hopfCubePhiJet x x) = 0 := by
    rw [mul_sub,hA,hB,sub_self]
  have ha := (mul_eq_zero.mp hm).resolve_right (by linarith only [hφ,hX])
  rw [hv,ha,zero_smul]

theorem hopfCubeNorthJet_bijective {x : X3} (hx : x ∈ HopfSpatialOpenCube) :
    Bijective (hopfCubeNorthJet x) := by
  have hi : Injective (hopfCubeNorthJet x) := by
    intro u v h
    apply sub_eq_zero.mp
    apply hopfCubeNorthJet_zero_kernel hx (u-v)
    rw [map_sub,h,sub_self]
  exact ⟨hi,LinearMap.injective_iff_surjective (f := (hopfCubeNorthJet x).toLinearMap) |>.mp hi⟩

/-- Matrix in the actual coordinate unit vectors, not in an independently
chosen frame. The entries use the true Fréchet derivative. -/
def hopfCubeNorthDerivativeMatrix (x : X3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => fderiv ℝ hopfCubeNorthCoordinate x (Pi.single j (1:ℝ)) i

private theorem hopfCubePhiJet_coordinates (x v : X3) :
    hopfCubePhiJet x v =
      hopfCubePhiJet x (Pi.single 0 (1:ℝ))*v 0 +
      hopfCubePhiJet x (Pi.single 1 (1:ℝ))*v 1 +
      hopfCubePhiJet x (Pi.single 2 (1:ℝ))*v 2 := by
  norm_num [hopfCubePhiJet,hopfCubeFactorJet,smul_apply,
    ContinuousLinearMap.proj_apply,Pi.single_apply,Fin.ext_iff]
  ring

theorem hopfCubeNorthDerivativeMatrix_det {x : X3} (hφ : hopfCubePhi x ≠ 0) :
    Matrix.det (hopfCubeNorthDerivativeMatrix x) =
      (hopfCubePhi x - hopfCubePhiJet x x) / (hopfCubePhi x)^4 := by
  have hd := (hopfCubeNorthCoordinate_hasFDerivAt hφ).fderiv
  rw [Matrix.det_fin_three,hopfCubePhiJet_coordinates x x]
  simp only [hopfCubeNorthDerivativeMatrix,hd,hopfCubeNorthJet_slots]
  norm_num [Pi.single_apply,Fin.ext_iff]
  field_simp
  ring

theorem hopfCubeNorthDerivativeMatrix_det_pos {x : X3} (hx : x ∈ HopfSpatialOpenCube) :
    0 < Matrix.det (hopfCubeNorthDerivativeMatrix x) := by
  have hp := hopfCubePhi_pos hx
  have hX := hopfCubePhiJet_radial_nonpos hx
  rw [hopfCubeNorthDerivativeMatrix_det hp.ne']
  exact div_pos (by linarith only [hp,hX]) (pow_pos hp _)

#print axioms hopfCubePhi_pos
#print axioms hopfCubePhi_hasFDerivAt
#print axioms hopfCubePhiJet_radial_nonpos
#print axioms hopfCubeNorthCoordinate_hasFDerivAt
#print axioms hopfCubeNorthJet_slots
#print axioms hopfCubeNorthJet_bijective
#print axioms hopfCubeNorthDerivativeMatrix_det
#print axioms hopfCubeNorthDerivativeMatrix_det_pos

end CannasHarness.Ch17ActualHopf

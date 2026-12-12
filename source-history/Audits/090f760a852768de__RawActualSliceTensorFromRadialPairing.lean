import CannasHarness.Chapter28ActualSliceTensorFromRadialPairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open CannasHarness.Chapter28ActualSliceTensorFromRadialPairing
namespace RawActualSliceTensorFromRadialPairing

abbrev W := ℝ×ℝ

def J : W≃ₗ[ℝ]W where
  toFun z := (-z.2,z.1)
  invFun z := (z.2,-z.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' a b := by ext <;> simp [add_comm]
  map_smul' t a := by ext <;> simp

def areaValue (u v:W) : ℝ := u.1*v.2-u.2*v.1
def radiusValue (u v:W) : ℝ := -(u.1*v.1+u.2*v.2)

def area : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ areaValue
  (by intros; simp [areaValue]; ring)
  (by intros; simp [areaValue]; ring)
  (by intros; simp [areaValue]; ring)
  (by intros; simp [areaValue]; ring)

def radius : LinearMap.BilinForm ℝ W := LinearMap.mk₂ ℝ radiusValue
  (by intros; simp [radiusValue]; ring)
  (by intros; simp [radiusValue]; ring)
  (by intros; simp [radiusValue]; ring)
  (by intros; simp [radiusValue]; ring)

theorem area_rotation (u v:W) : area (J u) v=radius u v := by
  change -u.2*v.2-u.1*v.1=-(u.1*v.1+u.2*v.2)
  ring

/-- A real quarter-turn and negative radial Hamiltonian pairing
recover the positive oriented area at the center of an actual ball. -/
theorem signed_planar_slice_center :
    area (1,0) (0,1)=radius (J.symm (1,0)) (0,1) ∧
    radius (J.symm (1,0)) (0,1)=1 := by
  have hB := actualSliceTensor_zero_of_radialPairing J
    (Metric.ball (0:W) 1) Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)
    (fun _↦area) radius (fun _ _↦continuousAt_const)
    (fun u _ v↦area_rotation u v) (1,0) (0,1)
  refine ⟨hB,?_⟩
  change -((0:ℝ)*0+(-1)*1)=1
  norm_num

end RawActualSliceTensorFromRadialPairing

#print axioms CannasHarness.Chapter28ActualSliceTensorFromRadialPairing.actualSliceTensor_zero_of_radialPairing
#print axioms CannasHarness.Chapter28ActualSliceTensorFromRadialPairing.actualTwoSliceTensors_zero_of_same_radialPairing
#print axioms RawActualSliceTensorFromRadialPairing.signed_planar_slice_center


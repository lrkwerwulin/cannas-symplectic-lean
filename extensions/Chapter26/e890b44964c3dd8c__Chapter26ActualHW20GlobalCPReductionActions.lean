import CannasHarness.Chapter26ActualHW20GlobalCPUnitaryMoment
import CannasHarness.Chapter26ActualHW20GlobalCPTorusMoment
import CannasHarness.Chapter26ActualHW20NativeCPReduction
/-! The two original natural actions agree on every point of the exact
already verified scalar-circle reduction with the indicated literal
actions on its sphere. No new reduced space or symplectic form. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch25HW19Unitary Ch25HW19Weights Ch26HW20Hopf
open CannasHarness.Chapter29StandardCircleProductManifold
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch25HW19Unitary
open scoped CannasHarness.Smooth.Ch25HW19Weights
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "M" => Matrix N N ℂ
local notation "U" => Matrix.unitaryGroup N ℂ
local notation "K" => UnitaryModel N
local notation "T" => N → Circle
local notation "S" => BookRoundSphere n

private theorem hw20_sphere_of_same_sq (q : E) (z : S) (h : bookSquareNorm q = bookSquareNorm z.val) :
    q ∈ sphere (0 : E) 1 := by
  apply mem_sphere_zero_iff_norm.mpr
  have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  change ‖q‖ ^ 2 = ‖z.val‖ ^ 2 at h
  rw [hz] at h
  nlinarith [norm_nonneg q]

def hw20UnitarySphereMap (g : U) (z : S) : S :=
  ⟨hw20ComplexMatrixLinear (g:M) z.val,
    hw20_sphere_of_same_sq _ z (hw20UnitaryLinearLift_squareNorm g z.val)⟩

def hw20TorusSphereMap (g : T) (z : S) : S :=
  ⟨hw20TorusDiagonalLinear g z.val,
    hw20_sphere_of_same_sq _ z (hw20TorusLinearLift_squareNorm g z.val)⟩

private theorem hw20Sphere_nonzero (z : S) : z.val ≠ 0 :=
  norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp z.property).symm ▸ one_ne_zero)

theorem hw20OriginalCPUnitaryAction_fromSphereReduction (g : U) (z : S) :
    (hw20OriginalCPUnitaryAction n).action g
      (hw20ActualReductionDiffeo n (hw20SphereToReduction n z)) =
    hw20ActualReductionDiffeo n (hw20SphereToReduction n (hw20UnitarySphereMap g z)) := by
  rw [hw20ReductionDiffeo_sphereProjection n z, hw20ReductionDiffeo_sphereProjection n (hw20UnitarySphereMap g z)]
  exact hw20OriginalCPUnitaryAction_on_ray g z.val (hw20Sphere_nonzero z)

theorem hw20OriginalCPTorusAction_fromSphereReduction (g : T) (z : S) :
    (hw20OriginalCPTorusAction n).action g
      (hw20ActualReductionDiffeo n (hw20SphereToReduction n z)) =
    hw20ActualReductionDiffeo n (hw20SphereToReduction n (hw20TorusSphereMap g z)) := by
  rw [hw20ReductionDiffeo_sphereProjection n z, hw20ReductionDiffeo_sphereProjection n (hw20TorusSphereMap g z)]
  exact hw20OriginalCPTorusAction_on_ray g z.val (hw20Sphere_nonzero z)

theorem hw20OriginalHW20_3 (n : ℕ) :
    (hw20OriginalCPTorusAction n).IsHamiltonian (hw20OriginalFubiniStudy n) ∧
    (hw20OriginalCPUnitaryAction n).IsHamiltonian (hw20OriginalFubiniStudy n) :=
  ⟨hw20OriginalCPTorus_isHamiltonian n, hw20OriginalCPUnitary_isHamiltonian n⟩

#print axioms hw20OriginalCPUnitaryAction_fromSphereReduction
#print axioms hw20OriginalCPTorusAction_fromSphereReduction
#print axioms hw20OriginalHW20_3
end CannasHarness.Smooth.Ch26HW20NativeCP

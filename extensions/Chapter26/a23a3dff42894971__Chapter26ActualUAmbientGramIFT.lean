import CannasHarness.Chapter26ActualUAmbientGramCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual smooth ambient inverse of the full U mean Gram coordinates
on a genuine neighborhood of the identity. -/

namespace CannasHarness.Smooth.Ch26FullUnitary

open Matrix Set
open scoped Matrix.Norms.Operator ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

def uAmbientIFT : OpenPartialHomeomorph Mat Mat :=
  (uNormalPhi_contDiff (n:=n)).contDiffAt.toOpenPartialHomeomorph uNormalPhi
    (f' := ContinuousLinearEquiv.refl ℝ Mat) uNormalPhi_hasFDerivAt_one (by simp)

@[simp] theorem uAmbientIFT_apply (A : Mat) : uAmbientIFT A = uNormalPhi A := rfl

theorem uAmbientIFT_one_source : (1:Mat) ∈ uAmbientIFT.source :=
  ContDiffAt.mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ Mat) (uNormalPhi_contDiff (n:=n)).contDiffAt
    uNormalPhi_hasFDerivAt_one (by simp)

theorem uAmbientIFT_zero_target : (0:Mat) ∈ uAmbientIFT.target := by
  simpa only [uAmbientIFT_apply, uNormalPhi_one] using
    (uAmbientIFT (n:=n)).map_source uAmbientIFT_one_source

@[simp] theorem uAmbientIFT_symm_zero : (uAmbientIFT (n:=n)).symm (0:Mat) = 1 := by
  simpa only [uAmbientIFT_apply, uNormalPhi_one] using
    (uAmbientIFT (n:=n)).left_inv uAmbientIFT_one_source

def uAmbientRegular : Set Mat :=
  fderiv ℝ (uNormalPhi (n:=n)) ⁻¹' Set.range ((↑) : (Mat ≃L[ℝ] Mat) → (Mat →L[ℝ] Mat))

theorem uAmbientRegular_open : IsOpen (uAmbientRegular (n:=n)) :=
  ContinuousLinearEquiv.isOpen.preimage (uNormalPhi_contDiff.continuous_fderiv (by simp))

theorem uAmbientRegular_one : (1:Mat) ∈ uAmbientRegular := by
  refine ⟨ContinuousLinearEquiv.refl ℝ Mat, ?_⟩
  exact uNormalPhi_hasFDerivAt_one.fderiv.symm

def uAmbientSource : Set Mat := (uAmbientIFT (n:=n)).source ∩ uAmbientRegular

def uAmbientTarget : Set Mat := (uAmbientIFT (n:=n)).target ∩ uAmbientIFT.symm ⁻¹' uAmbientSource

theorem uAmbientSource_open : IsOpen (uAmbientSource (n:=n)) :=
  (uAmbientIFT (n:=n)).open_source.inter uAmbientRegular_open

theorem uAmbientTarget_open : IsOpen (uAmbientTarget (n:=n)) :=
  (uAmbientIFT (n:=n)).isOpen_inter_preimage_symm uAmbientSource_open

theorem uAmbientSource_one : (1:Mat) ∈ uAmbientSource :=
  ⟨uAmbientIFT_one_source,uAmbientRegular_one⟩

theorem uAmbientTarget_zero : (0:Mat) ∈ uAmbientTarget := by
  refine ⟨uAmbientIFT_zero_target,?_⟩
  change uAmbientIFT.symm (0:Mat) ∈ uAmbientSource
  rw [uAmbientIFT_symm_zero]
  exact uAmbientSource_one

theorem uAmbient_forward_maps : MapsTo (uNormalPhi (n:=n)) uAmbientSource uAmbientTarget := by
  intro A hA
  rw [← uAmbientIFT_apply]
  refine ⟨uAmbientIFT.map_source hA.1,?_⟩
  change uAmbientIFT.symm (uAmbientIFT A) ∈ uAmbientSource
  rw [uAmbientIFT.left_inv hA.1]
  exact hA

theorem uAmbient_inverse_right {X : Mat} (hX : X ∈ uAmbientTarget) :
    uNormalPhi (uAmbientIFT.symm X) = X := by
  rw [← uAmbientIFT_apply]
  exact uAmbientIFT.right_inv hX.1

theorem uAmbient_inverse_left {A : Mat} (hA : A ∈ uAmbientSource) :
    uAmbientIFT.symm (uNormalPhi A) = A := by
  rw [← uAmbientIFT_apply]
  exact uAmbientIFT.left_inv hA.1

theorem uAmbientInverse_contDiffAt {X : Mat} (hX : X ∈ uAmbientTarget) :
    ContDiffAt ℝ ∞ uAmbientIFT.symm X := by
  obtain ⟨e,he⟩ := hX.2.2
  have hA : ContDiffAt ℝ ∞ (uNormalPhi (n:=n)) (uAmbientIFT.symm X) :=
    uNormalPhi_contDiff.contDiffAt
  have hd : HasFDerivAt uNormalPhi (e : Mat →L[ℝ] Mat) (uAmbientIFT.symm X) := by
    rw [he]
    exact (hA.differentiableAt (by simp)).hasFDerivAt
  exact (uAmbientIFT (n:=n)).contDiffAt_symm (f₀' := e) (a := X) hX.1 hd hA

theorem uAmbientInverse_contDiffOn :
    ContDiffOn ℝ ∞ (uAmbientIFT (n:=n)).symm uAmbientTarget :=
  fun _ h => (uAmbientInverse_contDiffAt h).contDiffWithinAt

theorem uAmbientInverse_hasFDerivAt_zero :
    HasFDerivAt (uAmbientIFT (n:=n)).symm (ContinuousLinearMap.id ℝ Mat) (0:Mat) := by
  have hd : HasFDerivAt (uAmbientIFT (n:=n))
      ((ContinuousLinearEquiv.refl ℝ Mat) : Mat →L[ℝ] Mat) (uAmbientIFT.symm (0:Mat)) := by
    rw [uAmbientIFT_symm_zero]
    exact uNormalPhi_hasFDerivAt_one
  exact (uAmbientIFT (n:=n)).hasFDerivAt_symm
    (f' := ContinuousLinearEquiv.refl ℝ Mat) (a := (0:Mat)) uAmbientIFT_zero_target hd

#print axioms uAmbientIFT
#print axioms uAmbientSource_one
#print axioms uAmbientTarget_open
#print axioms uAmbientInverse_contDiffOn
#print axioms uAmbientInverse_hasFDerivAt_zero

end
end CannasHarness.Smooth.Ch26FullUnitary

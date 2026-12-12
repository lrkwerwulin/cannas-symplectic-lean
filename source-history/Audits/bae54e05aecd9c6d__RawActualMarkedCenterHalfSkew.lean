import CannasHarness.Chapter28ActualMarkedCenterHalfSkew
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open LinearMap
open CannasHarness.Chapter28ActualMarkedCenterHalfSkew
namespace RawActualMarkedCenterHalfSkew

abbrev B := ℝ×ℝ
abbrev A := B→ₗ[ℝ]ℝ
abbrev S := ℝ×ℝ
abbrev X := CenterTangent A B S

def value (c:ℝ) (v w:X) : ℝ :=
  v.1 w.2.1-w.1 v.2.1+c*(v.2.1.1*w.2.1.2-v.2.1.2*w.2.1.1)+
    (v.2.2.1*w.2.2.2-v.2.2.2*w.2.2.1)

def form (c:ℝ) : LinearMap.BilinForm ℝ X := LinearMap.mk₂ ℝ (value c)
  (by intros; simp [value]; ring)
  (by intros; simp [value]; ring)
  (by intros; simp [value]; ring)
  (by intros; simp [value]; ring)

theorem form_alt (c:ℝ) : (form c).IsAlt := by
  intro v
  change value c v v=0
  unfold value
  ring

theorem form_angle (c:ℝ) (a:A) (v:X) : form c (centerAngle a) v=a v.2.1 := by
  change value c (centerAngle a) v=a v.2.1
  simp [value,centerAngle]

theorem form_slice (v w:S) : form 0 (centerSlice v) (centerSlice w)=form 2 (centerSlice v) (centerSlice w) := by
  change value 0 (centerSlice v) (centerSlice w)=value 2 (centerSlice v) (centerSlice w)
  simp [value,centerSlice]

theorem form_flip (c:ℝ) (v w:X) : form c (centerFlip v) (centerFlip w)=form c v w := by
  change value c (centerFlip v) (centerFlip w)=value c v w
  simp [value,centerFlip]

/-- This tests a genuinely nonzero free plane defect, with two
free directions and a genuine nonzero signed complex slice block. -/
theorem actual_nonzero_defect_removed :
    let v : X := centerBase (1,0)
    let w : X := centerBase (0,1)
    let g := centerHalfSlope (LinearEquiv.refl ℝ A) (centerResidual (form 0) (form 2))
    form 0 v w=0 ∧ form 2 v w=2 ∧
    form 0 (actualCenterHalfShear g v) (actualCenterHalfShear g w)=2 := by
  let v : X := centerBase (1,0)
  let w : X := centerBase (0,1)
  have h0 : form 0 v w=0 := by change value 0 v w=0; norm_num [v,w,value,centerBase]
  have h2 : form 2 v w=2 := by change value 2 v w=2; norm_num [v,w,value,centerBase]
  have h := actualCenterHalfShear_pulls_two_tensors (form 0) (form 2) (form_alt 0) (form_alt 2)
    (LinearEquiv.refl ℝ A) (form_angle 0) (form_angle 2) form_slice (form_flip 0) (form_flip 2) v w
  exact ⟨h0,h2,h.trans h2⟩

end RawActualMarkedCenterHalfSkew

#print axioms CannasHarness.Chapter28ActualMarkedCenterHalfSkew.actualCenterTensorDifference_is_freeBase
#print axioms CannasHarness.Chapter28ActualMarkedCenterHalfSkew.centerHalfSlope_eval
#print axioms CannasHarness.Chapter28ActualMarkedCenterHalfSkew.actualCenterHalfShear_pulls_two_tensors
#print axioms RawActualMarkedCenterHalfSkew.actual_nonzero_defect_removed


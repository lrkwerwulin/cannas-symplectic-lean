import CannasHarness.Chapter11HoferNativeFirstOrderSupremum
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compare the full smooth monotone [0,1] cutoff class with the
class which is literally 0 far to the left and 1 far to the right.
Each original cutoff is copied, with its derivative, on every finite
height window by a cutoff in the narrower class. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16500000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Filter Topology
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferEnergy

def IsEndNormalizedHoferCutoff (c : AdmissibleHoferCutoff) : Prop :=
  ∃ R : ℝ,0≤R ∧ (∀ x≤-R,c.toFun x=0) ∧ (∀ x : ℝ,R≤x→c.toFun x=1)

abbrev EndNormalizedHoferCutoff := {c : AdmissibleHoferCutoff // IsEndNormalizedHoferCutoff c}

private def modelEndNormalizedCutoff (c : AdmissibleHoferCutoff) (r x : ℝ) : ℝ :=
  1 - (1-Real.smoothTransition (x-r)) * (1-Real.smoothTransition (x+r+1)*c.toFun x)

private theorem model_end_normalized_smooth (c : AdmissibleHoferCutoff) (r : ℝ) :
    ContDiff ℝ ∞ (modelEndNormalizedCutoff c r) := by
  have hL : ContDiff ℝ ∞ (fun x : ℝ=>Real.smoothTransition (x+r+1)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)
  have hR : ContDiff ℝ ∞ (fun x : ℝ=>Real.smoothTransition (x-r)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_const.sub ((contDiff_const.sub hR).mul (contDiff_const.sub (hL.mul c.smooth)))

private theorem model_end_normalized_low (c : AdmissibleHoferCutoff) (r x : ℝ) :
    0≤modelEndNormalizedCutoff c r x := by
  have hL : 0≤Real.smoothTransition (x+r+1)*c.toFun x :=
    mul_nonneg (Real.smoothTransition.nonneg _) (c.lower x)
  have hR : Real.smoothTransition (x+r+1)*c.toFun x≤1 := by
    calc
      _≤1*1 := mul_le_mul (Real.smoothTransition.le_one _) (c.upper x) (c.lower x) zero_le_one
      _=1 := one_mul _
  unfold modelEndNormalizedCutoff
  apply sub_nonneg.mpr
  calc
    _≤(1:ℝ)*1 := mul_le_mul (sub_le_self _ (Real.smoothTransition.nonneg _))
      (sub_le_self _ hL) (sub_nonneg.mpr hR) zero_le_one
    _=1 := one_mul _

private theorem model_end_normalized_high (c : AdmissibleHoferCutoff) (r x : ℝ) :
    modelEndNormalizedCutoff c r x≤1 := by
  unfold modelEndNormalizedCutoff
  apply sub_le_self
  apply mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  apply sub_nonneg.mpr
  calc
    _≤(1:ℝ)*1 := mul_le_mul (Real.smoothTransition.le_one _) (c.upper x) (c.lower x) zero_le_one
    _=1 := one_mul _

private theorem model_end_normalized_mono (c : AdmissibleHoferCutoff) (r : ℝ) :
    Monotone (modelEndNormalizedCutoff c r) := by
  intro x y hxy
  have hR : Real.smoothTransition (x-r)≤Real.smoothTransition (y-r) :=
    Real.smoothTransition.monotone (sub_le_sub_right hxy r)
  have hL : Real.smoothTransition (x+r+1)≤Real.smoothTransition (y+r+1) :=
    Real.smoothTransition.monotone (by linarith)
  have hc : c.toFun x≤c.toFun y :=
    monotone_of_deriv_nonneg (c.smooth.differentiable (by simp)) c.deriv_nonneg hxy
  have hM := mul_le_mul hL hc (c.lower x) (Real.smoothTransition.nonneg (y+r+1))
  have hX : Real.smoothTransition (y+r+1)*c.toFun y≤1 := by
    calc
      _≤(1:ℝ)*1 := mul_le_mul (Real.smoothTransition.le_one _) (c.upper y) (c.lower y) zero_le_one
      _=1 := one_mul _
  exact sub_le_sub_left (mul_le_mul (sub_le_sub_left hR 1) (sub_le_sub_left hM 1)
    (sub_nonneg.mpr hX) (sub_nonneg.mpr (Real.smoothTransition.le_one _))) 1

/-- Exact 0/1-tail normalization without rescaling values on the
chosen height window. -/
def endNormalizedHoferCutoffMatching (c : AdmissibleHoferCutoff) (r : ℝ) (hr : 0≤r) :
    EndNormalizedHoferCutoff := by
  let d : AdmissibleHoferCutoff :=
    ⟨modelEndNormalizedCutoff c r,model_end_normalized_smooth c r,model_end_normalized_low c r,
      model_end_normalized_high c r,fun _=>(model_end_normalized_mono c r).deriv_nonneg⟩
  refine ⟨d,r+1,by linarith,?_,?_⟩
  · intro x hx
    change modelEndNormalizedCutoff c r x=0
    unfold modelEndNormalizedCutoff
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : x+r+1≤0),
      Real.smoothTransition.zero_of_nonpos (by linarith : x-r≤0)]
    ring
  · intro x hx
    change modelEndNormalizedCutoff c r x=1
    unfold modelEndNormalizedCutoff
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1≤x-r)]
    ring

theorem native_end_normalized_cutoff_matches_window
    (c : AdmissibleHoferCutoff) (r : ℝ) (hr : 0≤r) {x : ℝ}
    (hx : x∈Icc (-r) r) :
    (endNormalizedHoferCutoffMatching c r hr).1.toFun x=c.toFun x := by
  change modelEndNormalizedCutoff c r x=c.toFun x
  unfold modelEndNormalizedCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1] : 1≤x+r+1),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.2] : x-r≤0)]
  ring

theorem native_end_normalized_cutoff_matches_original_germ
    (c : AdmissibleHoferCutoff) (r : ℝ) (hr : 0≤r) {x : ℝ}
    (hx : x∈Ioo (-r) r) :
    (endNormalizedHoferCutoffMatching c r hr).1.toFun =ᶠ[𝓝 x] c.toFun := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact native_end_normalized_cutoff_matches_window c r hr ⟨hy.1.le,hy.2.le⟩

theorem strict_hofer_cutoff_not_end_normalized : ¬IsEndNormalizedHoferCutoff strictHoferCutoff := by
  rintro ⟨R,_,hL,_⟩
  exact (strictHoferCutoff_strict (-R)).1.ne' (hL (-R) le_rfl)

#print axioms native_end_normalized_cutoff_matches_window
#print axioms native_end_normalized_cutoff_matches_original_germ
#print axioms strict_hofer_cutoff_not_end_normalized
end CannasHarness.Smooth.Ch11HoferEnergy

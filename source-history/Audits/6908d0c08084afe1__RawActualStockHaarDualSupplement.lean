import CannasHarness.Chapter28ActualStockHaarDualSection
import Mathlib.Analysis.Normed.Operator.Prod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.RawActualStockHaarDualSupplement
open CannasHarness.Chapter28ActualStockHaarDualSection

local notation "T" => (Unit→Circle)
abbrev RawE : Type := Prod ℝ Complex
def rawZ : Submodule ℝ RawE := ⊤

private def rawRotation : T→*(RawE→L[ℝ]RawE) where
  toFun g := (ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ))
  map_one' := by
    apply ContinuousLinearMap.ext
    intro z
    change (z.1,(1:ℂ)*z.2)=z
    exact Prod.ext rfl (one_mul _)
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · change ((g ()*h ():Circle):ℂ)*z.2=(g ():ℂ)*((h ():ℂ)*z.2)
      rw [Circle.coe_mul,mul_assoc]

private theorem rawContinuous : Continuous (fun g:T↦rawRotation g) := by
  change Continuous (fun g:T↦(ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)))
  have h : Continuous (fun g:T↦(g ():ℂ)) :=
    (show Continuous (fun c:Circle↦(c:ℂ)) from continuous_subtype_val).comp
      (show Continuous (fun g:T↦g ()) from continuous_apply ())
  exact Continuous.prod_mapL ℝ continuous_const ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp h)

private theorem rawStable (g:T) (z:rawZ) : rawRotation g z.val∈rawZ := Submodule.mem_top

private def rawA : rawZ→L[ℝ]ℝ := (ContinuousLinearMap.fst ℝ ℝ ℂ).comp rawZ.subtypeL

private def rawSlantedSection : ℝ→ₗ[ℝ]rawZ :=
  ((LinearMap.id:ℝ→ₗ[ℝ]ℝ).prod Complex.ofRealCLM.toLinearMap).codRestrict rawZ (fun _↦Submodule.mem_top)

private theorem rawBefore (t:ℝ) : rawA (rawSlantedSection t)=t := rfl

private theorem rawAInvariant (g:T) (z:rawZ) : rawA ⟨rawRotation g z.val,rawStable g z⟩=rawA z := rfl

/-- The literal Haar average corrects a genuinely slanted section
(t,t) under complex rotation to the actual fixed section (t,0),
with the same real readout. -/
theorem raw_slanted_section_averages_to_fixed_axis (t:ℝ) :
    (rawSlantedSection t).val=(t,(t:ℂ)) ∧
      (actualStockAveragedDualSection rawZ rawRotation rawContinuous rawStable rawSlantedSection t).val=(t,0) := by
  refine ⟨rfl,?_⟩
  let S := actualStockAveragedDualSection rawZ rawRotation rawContinuous rawStable rawSlantedSection
  let z : RawE := (S t).val
  have hfst : z.1=t :=
    actualStockAveragedDualSection_preserves_rightInverse rawZ rawRotation rawContinuous rawStable
      rawSlantedSection rawA rawAInvariant rawBefore t
  let minus : T := fun _↦-(1:Circle)
  have h := actualStockAveragedDualSection_fixed rawZ rawRotation rawContinuous rawStable rawSlantedSection minus t
  change rawRotation minus z=z at h
  have hh := congrArg (fun q:RawE↦q.2) h
  change (-(1:ℂ))*z.2=z.2 at hh
  have hz : -z.2=z.2 := by simpa only [neg_mul,one_mul] using hh
  have hTwo : (2:ℂ)*z.2=0 := by
    have hh' := congrArg (fun y:ℂ↦y+z.2) hz
    rw [neg_add_cancel,←two_mul] at hh'
    exact hh'.symm
  exact Prod.ext hfst ((mul_eq_zero.mp hTwo).resolve_left (by norm_num))

#print axioms raw_slanted_section_averages_to_fixed_axis
end CannasHarness.RawActualStockHaarDualSupplement

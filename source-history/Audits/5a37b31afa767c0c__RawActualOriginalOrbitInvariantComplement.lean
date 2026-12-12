import CannasHarness.Chapter28ActualOriginalOrbitInvariantComplement
import Mathlib.Analysis.Normed.Operator.Prod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.RawActualOriginalOrbitInvariantComplement
open CannasHarness.Chapter28ActualStockHaarFixedComplement

local notation "T" => (Unit→Circle)
abbrev RawE := ℝ × ℂ

private def rawStockRepresentation : T→*(RawE→L[ℝ]RawE) where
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

private theorem rawStockRepresentation_continuous :
    Continuous (fun g:T↦rawStockRepresentation g) := by
  change Continuous (fun g:T↦(ContinuousLinearMap.id ℝ ℝ).prodMap ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)))
  have h : Continuous (fun g:T↦(g ():ℂ)) :=
    (show Continuous (fun c:Circle↦(c:ℂ)) from continuous_subtype_val).comp
      (show Continuous (fun g:T↦g ()) from continuous_apply ())
  exact Continuous.prod_mapL ℝ continuous_const ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp h)

def literalFixedRealAxis : Submodule ℝ RawE := (ContinuousLinearMap.snd ℝ ℝ ℂ).toLinearMap.ker

private theorem rawStockRepresentation_fixes (g:T) (x:literalFixedRealAxis) :
    rawStockRepresentation g x.val=x.val := by
  have hx : x.val.2=0 := x.property
  apply Prod.ext
  · rfl
  · change (g ():ℂ)*x.val.2=x.val.2
    rw [hx,mul_zero]

/-- The exact fixed real axis and genuine nonconstant complex
rotation mixed representation have an invariant complement,
without a complement or metric included in the input. -/
theorem raw_real_axis_invariant_complement_under_complex_rotation :
    ∃W:Submodule ℝ RawE,IsCompl literalFixedRealAxis W ∧
      ∀ (g:T)(w:W),(w.val.1,(g ():ℂ)*w.val.2)∈W :=
  exists_actualStockInvariantComplement_of_fixedSubspace rawStockRepresentation
    rawStockRepresentation_continuous literalFixedRealAxis rawStockRepresentation_fixes

#print axioms raw_real_axis_invariant_complement_under_complex_rotation
end CannasHarness.RawActualOriginalOrbitInvariantComplement

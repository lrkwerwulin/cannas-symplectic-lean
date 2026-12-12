import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
namespace CannasHarness.Chapter28ActualTransverseSubspaceFrame

variable {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal sum of the actual passive real subspace and the
complex weight-frame embedding, with no separately chosen ambient
linear model or continuous inverse assumed. -/
def actualTransverseSubspaceFrame (Y W:Submodule ℝ E)
    (e:F≃L[ℝ]W) : (Y×F)→L[ℝ]E :=
  Y.subtypeL.coprod (W.subtypeL.comp (e:F→L[ℝ]W))

theorem actualTransverseSubspaceFrame_value (Y W:Submodule ℝ E)
    (e:F≃L[ℝ]W) (x:Y×F) :
    actualTransverseSubspaceFrame Y W e x=x.1.val+(e x.2).val := rfl

theorem actualTransverseSubspaceFrame_injective (Y W:Submodule ℝ E)
    (e:F≃L[ℝ]W) (hDisj:Disjoint Y W) :
    Injective (actualTransverseSubspaceFrame Y W e) := by
  let L := actualTransverseSubspaceFrame Y W e
  have hZero (x:Y×F) (hx:L x=0) : x=0 := by
    change x.1.val+(e x.2).val=0 at hx
    have he : x.1.val=-(e x.2).val := by
      have hh := congrArg (fun z:E↦z-(e x.2).val) hx
      simpa only [add_sub_cancel_right,zero_sub] using hh
    have hxW : x.1.val∈W := he.symm ▸ W.neg_mem (e x.2).property
    have hxY := (Submodule.disjoint_def.mp hDisj) x.1.val x.1.property hxW
    rw [hxY,zero_add] at hx
    refine Prod.ext (Subtype.ext hxY) (e.injective ?_)
    change e x.2=e (0:F)
    rw [map_zero]
    exact Subtype.ext hx
  intro x y h
  change L x=L y at h
  apply sub_eq_zero.mp (hZero (x-y) ?_)
  rw [map_sub,h,sub_self]

theorem actualTransverseSubspaceFrame_range (Y W:Submodule ℝ E)
    (e:F≃L[ℝ]W) :
    (actualTransverseSubspaceFrame Y W e).toLinearMap.range=Y⊔W := by
  ext z; constructor
  · rintro ⟨x,rfl⟩
    change x.1.val+(e x.2).val∈Y⊔W
    exact Submodule.add_mem_sup x.1.property (e x.2).property
  · intro hz
    obtain ⟨y,hy,w,hw,hEq⟩ := Submodule.mem_sup.mp hz
    refine ⟨(⟨y,hy⟩,e.symm ⟨w,hw⟩),?_⟩
    change y+(e (e.symm ⟨w,hw⟩)).val=z
    rwa [e.apply_symm_apply]

/-- Actual passive and active actions assemble into the exact
original ambient linear intertwining equation. -/
theorem actualTransverseSubspaceFrame_intertwines (Y W:Submodule ℝ E)
    (e:F≃L[ℝ]W) (A:E→L[ℝ]E) (Q:F→L[ℝ]F)
    (hY:∀y:Y,A y.val=y.val) (hW:∀v:F,A (e v).val=(e (Q v)).val)
    (x:Y×F) :
    actualTransverseSubspaceFrame Y W e (x.1,Q x.2)=
      A (actualTransverseSubspaceFrame Y W e x) := by
  change x.1.val+(e (Q x.2)).val=A (x.1.val+(e x.2).val)
  rw [map_add,hY,hW]

#print axioms actualTransverseSubspaceFrame_injective
#print axioms actualTransverseSubspaceFrame_range
#print axioms actualTransverseSubspaceFrame_intertwines
end CannasHarness.Chapter28ActualTransverseSubspaceFrame

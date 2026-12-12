import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
namespace CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group H]
variable (R : H→* (E≃L[ℝ]E)) (W : Submodule ℝ E) (hW : ∀ (g : H)(w : W),R g w.val∈W)

/-- Actual continuous linear restriction to the prescribed normal
invariant slice, with inverse the actual action of g⁻¹. -/
def actualRestrictedLinearNormalEquiv (g : H) : W≃L[ℝ]W where
  toFun w := ⟨R g w.val,hW g w⟩
  invFun w := ⟨R g⁻¹ w.val,hW g⁻¹ w⟩
  left_inv w := by
    apply Subtype.ext
    change (R g⁻¹ * R g) w.val=w.val
    rw [←map_mul,inv_mul_cancel,map_one]
    rfl
  right_inv w := by
    apply Subtype.ext
    change (R g * R g⁻¹) w.val=w.val
    rw [←map_mul,mul_inv_cancel,map_one]
    rfl
  map_add' u v := by
    apply Subtype.ext
    exact (R g).map_add u.val v.val
  map_smul' a w := by
    apply Subtype.ext
    exact (R g).map_smul a w.val
  continuous_toFun :=
    ((R g).continuous.comp continuous_subtype_val).subtype_mk (hW g)
  continuous_invFun :=
    ((R g⁻¹).continuous.comp continuous_subtype_val).subtype_mk (hW g⁻¹)

def actualRestrictedLinearNormalRep : H→* (W≃L[ℝ]W) where
  toFun := actualRestrictedLinearNormalEquiv R W hW
  map_one' := by
    ext w
    change R 1 w.val=w.val
    rw [map_one]
    rfl
  map_mul' g k := by
    ext w
    change R (g*k) w.val=R g (R k w.val)
    rw [map_mul]
    rfl

theorem actualRestrictedLinearNormalRep_apply (g : H) (w : W) :
    (actualRestrictedLinearNormalRep R W hW g w).val=R g w.val := rfl

theorem actualRestrictedLinearNormalRep_norm_sub_le (g k : H) :
    ‖(actualRestrictedLinearNormalRep R W hW g).toContinuousLinearMap-
      (actualRestrictedLinearNormalRep R W hW k).toContinuousLinearMap‖≤
      ‖(R g).toContinuousLinearMap-(R k).toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  exact ContinuousLinearMap.le_opNorm ((R g).toContinuousLinearMap-(R k).toContinuousLinearMap) w.val

variable [TopologicalSpace H]
/-- Genuine operator-norm continuity is inherited by the same
restricted representation; pointwise continuity alone is not used. -/
theorem actualRestrictedLinearNormalRep_continuous
    (hR : Continuous (fun g : H↦(R g).toContinuousLinearMap)) :
    Continuous (fun g : H↦(actualRestrictedLinearNormalRep R W hW g).toContinuousLinearMap) := by
  rw [continuous_iff_continuousAt]
  intro g
  let f : H→(W→L[ℝ]W) := fun k↦(actualRestrictedLinearNormalRep R W hW k).toContinuousLinearMap
  let j : H→(E→L[ℝ]E) := fun k↦(R k).toContinuousLinearMap
  change ContinuousAt f g
  refine (Metric.continuousAt_iff' (f:=f) (b:=g)).mpr ?_
  intro ε hε
  have hJ : ContinuousAt j g := hR.continuousAt
  filter_upwards [(Metric.continuousAt_iff' (f:=j) (b:=g)).mp hJ ε hε] with k hk
  have hlt : ‖f k-f g‖<ε := (actualRestrictedLinearNormalRep_norm_sub_le R W hW k g).trans_lt (by
    simpa only [j,dist_eq_norm] using hk)
  exact (dist_eq_norm (f k) (f g)).symm ▸ hlt

end CannasHarness.Chapter28ActualRestrictedLinearNormalRepresentation

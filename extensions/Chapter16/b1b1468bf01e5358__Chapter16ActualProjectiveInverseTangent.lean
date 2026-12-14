import CannasHarness.Chapter16ActualGlobalPointwiseProjectiveFS
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-! The actual normalized affine chart has the entire model as its target.
The native derivatives of the literal forward chart and its literal inverse
are mutually inverse on the corresponding genuine tangent fibers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 960000
noncomputable section

open Set Function ChartedSpace IsManifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Ch16HW12Log

open Chapter24ActualOrdinaryProjectivePivots Chapter24ActualOrdinaryProjectiveAtlas

variable {n : ℕ}
local notation "H" => Fin (n+1+1)
local notation "V" => HW12ChartCoord n
local notation "Q" => ActualOrdinaryProjective (n+1)
local notation "IR" => 𝓘(ℝ,V)

local instance (n : ℕ) : ChartedSpace (HW12ChartCoord n) (ActualOrdinaryProjective (n+1)) :=
  actualOrdinaryProjectiveChartedSpace (n+1)

local instance (n : ℕ) :
    IsManifold (𝓘(ℝ,HW12ChartCoord n)) ∞ (ActualOrdinaryProjective (n+1)) :=
  hw12Projective_same_atlas_isManifold_real n

theorem hw12ActualProjectivePivot_inverse_contMDiff (i : H) :
    ContMDiff IR IR ∞ ((ordinaryStdChart i).symm : V → Q) := by
  have hh : ordinaryStdChart i ∈ atlas V Q := mem_range_self i
  have hm : ordinaryStdChart i ∈ maximalAtlas IR ∞ Q := subset_maximalAtlas hh
  apply contMDiffOn_univ.mp
  rw [← ordinaryStdChart_target i]
  exact contMDiffOn_symm_of_mem_maximalAtlas hm

theorem hw12ActualProjectivePivot_mdifferentiable (i : H) :
    (ordinaryStdChart i).MDifferentiable IR IR := by
  have hh : ordinaryStdChart i ∈ atlas V Q := mem_range_self i
  exact mdifferentiable_of_mem_atlas hh

theorem hw12ActualProjectivePivot_forward_comp_inverse_mfderiv (i : H) (z : V) :
    (mfderiv IR IR (ordinaryStdChart i : Q → V) ((ordinaryStdChart i).symm z)).comp
        (mfderiv IR IR ((ordinaryStdChart i).symm : V → Q) z) =
      ContinuousLinearMap.id ℝ (TangentSpace IR z) := by
  apply (hw12ActualProjectivePivot_mdifferentiable i).comp_symm_deriv
  rw [ordinaryStdChart_target i]
  exact mem_univ z

theorem hw12ActualProjectivePivot_inverse_comp_forward_mfderiv (i : H) (q : Q)
    (hq : q ∈ (ordinaryStdChart i).source) :
    (mfderiv IR IR ((ordinaryStdChart i).symm : V → Q) (ordinaryStdChart i q)).comp
        (mfderiv IR IR (ordinaryStdChart i : Q → V) q) =
      ContinuousLinearMap.id ℝ (TangentSpace IR q) :=
  (hw12ActualProjectivePivot_mdifferentiable i).symm_comp_deriv hq

#print axioms hw12ActualProjectivePivot_inverse_contMDiff
#print axioms hw12ActualProjectivePivot_mdifferentiable
#print axioms hw12ActualProjectivePivot_forward_comp_inverse_mfderiv
#print axioms hw12ActualProjectivePivot_inverse_comp_forward_mfderiv

end CannasHarness.Ch16HW12Log

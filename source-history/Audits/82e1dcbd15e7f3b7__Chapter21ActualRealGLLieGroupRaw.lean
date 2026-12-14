import CannasHarness.Chapter21ActualRealGLLieGroup

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.RAW.Chapter21ActualRealGLLieGroup

open CannasHarness.Chapter21ActualRealGLLieGroup

attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "I" => 𝓘(ℝ,M)

theorem raw_original_real_general_linear_group_is_lie :
    LieGroup I ∞ G ∧ T2Space G ∧ SecondCountableTopology G ∧
    (∀ g : G, (chartAt M g).source = Set.univ ∧
       (chartAt M g).target = {A : M | Matrix.det A ≠ 0} ∧
       ∀ u : G, chartAt M g u = (u : M)) ∧
    ContMDiff ((I).prod I) I ∞ (fun p : G × G => p.1 * p.2) ∧
    ContMDiff I I ∞ (fun g : G => g⁻¹) := by
  refine ⟨nativeGL_lieGroup,nativeGL_hausdorff,nativeGL_secondCountable,?_,
    nativeGL_smooth_mul,nativeGL_smooth_inv⟩
  intro g
  rw [nativeGL_chartAt]
  exact ⟨glChart_source,glChart_target,glChart_apply⟩

#print axioms raw_original_real_general_linear_group_is_lie

end CannasHarness.RAW.Chapter21ActualRealGLLieGroup

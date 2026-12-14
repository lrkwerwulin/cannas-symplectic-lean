import CannasHarness.Chapter22ActualGLExponentialIdentityComponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Topology
open scoped Matrix Matrix.Norms.Operator
open CannasHarness.Chapter21ActualRealMatrixAdjoint
  CannasHarness.Chapter22ActualGLExponentialIdentityComponent

namespace Chapter22ActualGLExponentialIdentityComponentRaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ

theorem literal_exponential_generation_of_connected_component :
    ((Subgroup.closure (Set.range fun X : M => glExp X (1 : ℝ))) : Set G) =
      connectedComponent (1 : G) :=
  actualGLExponentialSubgroup_eq_identityComponent

#print axioms literal_exponential_generation_of_connected_component
end Chapter22ActualGLExponentialIdentityComponentRaw

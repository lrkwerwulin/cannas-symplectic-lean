import CannasHarness.Chapter22ActualSO3GramIdentityChart
import CannasHarness.Chapter22ActualSO3GramAtlas
import CannasHarness.Chapter22ActualSO3GramAdjoint
import CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix Set
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint.Raw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint
local instance : ChartedSpace Skew SO3 := actualSO3GramChartedSpace
local notation "IG" => 𝓘(ℝ,Skew)
local instance : IsManifold IG ∞ SO3 := actualSO3Gram_isManifold
local instance : NormedAddCommGroup NativeSkewDual :=
  inferInstanceAs (NormedAddCommGroup (Skew →L[ℝ] ℝ))
local instance : NormedSpace ℝ NativeSkewDual :=
  inferInstanceAs (NormedSpace ℝ (Skew →L[ℝ] ℝ))
local notation "ID" => 𝓘(ℝ,NativeSkewDual)

theorem literal_gram_group_variable_ad (X Y : Skew) :
    (mfderiv IG IG (fun g : SO3 => actualSO3Adjoint g Y) (1 : SO3) X).val =
      X.val*Y.val - Y.val*X.val := by
  rw [actualSO3AdjointParameter_mfderiv_bracket,actualGramCommutator_val]

theorem literal_gram_group_variable_coad (ξ : NativeSkewDual) (X Y : Skew) :
    (let L : NativeSkewDual := mfderiv IG ID (fun g : SO3 => actualSO3Coadjoint g ξ) (1 : SO3) X
     L Y) = -ξ (actualGramCommutator X Y) :=
  actualSO3CoadjointParameter_mfderiv_signed ξ X Y

#print axioms literal_gram_group_variable_ad
#print axioms literal_gram_group_variable_coad
end CannasHarness.Chapter22ActualSO3GramInfinitesimalAdjoint.Raw

import CannasHarness.Chapter07ActualExactRelativeTimeExtension
import CannasHarness.Chapter07ActualCompactSpatialModelLift

/-! Actual all-real-time native extension of the given relative family,
preserving every original value on the exact original closed interval. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualNativeExactTimeExtension
open Chapter07ActualExactRelativeTimeExtension Ch07ActualCompactSpatialModelLift
open Ch07ActualManifoldFromModelPullback
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
  [T2Space M] [CompactSpace M] {k : ℕ}

/-- The true original boundary-smooth family admits a globally smooth
native extension, equal to the original family at EVERY original time
with literally preserved parameter, including both endpoints. No
smooth extension, compatible charts, or nonemptiness was supplied. -/
theorem exists_actual_native_exact_time_extension (A : ℝ→Form F M k)
    (hA : Form.IsSmoothFamily A timeInterval) :
    ∃ B : ℝ→Form F M k,Form.IsSmoothFamily B univ ∧ EqOn B A timeInterval := by
  by_cases hM : Nonempty M
  · letI : Nonempty M := hM
    obtain ⟨n,e,K,f,he,_,hK,hf,hZero,hPull⟩ := exists_actual_compact_spatial_model_lift A hA
    obtain ⟨G,hG,hEq⟩ := exists_actual_exact_model_time_extension hK f hf hZero
    let E := EuclideanSpace ℝ (Fin n)
    let B : ℝ→Form F M k := fun t=>manifoldPullback (F:=F) e (fun x=>G (t,x))
    have hU : range e⊆(univ:Set E) := subset_univ _
    have hB : Form.IsSmoothFamily B univ := manifoldPullback_family_smooth he hU G hG.contDiffOn
    refine ⟨B,hB,?_⟩
    intro t ht
    have heq : (fun y=>G (t,y))=(fun y=>f (t,y)) := funext fun y=>hEq ⟨ht,mem_univ y⟩
    exact (congrArg (manifoldPullback (F:=F) e) heq).trans (hPull t ht)
  · exact ⟨A,fun p=>(hM ⟨p⟩).elim,fun _ _=>rfl⟩

#print axioms exists_actual_native_exact_time_extension
end CannasHarness.Smooth.Ch07ActualNativeExactTimeExtension

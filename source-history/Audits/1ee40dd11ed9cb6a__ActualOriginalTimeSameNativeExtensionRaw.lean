import CannasHarness.Chapter07ActualNativeExactTimeExtension

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualNativeExactTimeExtension

/-- The original actual native one-form family extends globally while
keeping the SAME t and same original manifold on the whole [0,1]. -/
theorem ActualOriginalTimeSameNativeExtensionRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ,F) ∞ M]
    [T2Space M] [CompactSpace M]
    (a : ℝ→Form F M 1) (ha : Form.IsSmoothFamily a (Icc (0:ℝ) 1)) :
    ∃ A : ℝ→Form F M 1,Form.IsSmoothFamily A univ ∧
      ∀ t∈Icc (0:ℝ) 1, A t=a t := by
  obtain ⟨A,hA,hEq⟩ := exists_actual_native_exact_time_extension a ha
  exact ⟨A,hA,fun _ ht=>hEq ht⟩

#print axioms ActualOriginalTimeSameNativeExtensionRaw

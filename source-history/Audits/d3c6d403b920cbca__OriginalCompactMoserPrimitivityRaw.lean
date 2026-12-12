import CannasHarness.Chapter07ActualCompactManifoldPrimitive

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology Function
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualCompactManifoldPrimitive

/-- Independent consumer with actual chart-wise spatial d, at all
original times including 0 and 1. The pointwise primitives need not
be coherently chosen and the manifold is not assumed nonempty. -/
theorem OriginalCompactMoserPrimitivityRaw
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace F M]
    [IsManifold 𝓘(ℝ,F) ∞ M] [T2Space M] [CompactSpace M]
    (w : ℝ→Form F M 2) (hw : Form.IsSmoothFamily w (Icc (0:ℝ) 1))
    (h : ∀t∈Icc (0:ℝ) 1, ∃ a : Form F M 1,a.IsSmooth∧(w t-w 0).IsExteriorDerivative a) :
    ∃ a : ℝ→Form F M 1, Form.IsSmoothFamily a (Icc (0:ℝ) 1) ∧
      ∀ t∈Icc (0:ℝ) 1,∀ p : M,∀ y∈(chartAt F p).target,
        (w t-w 0).inChart p y=extDerivWithin ((a t).inChart p) (chartAt F p).target y := by
  obtain ⟨a,ha,hd⟩ := exists_actual_smooth_primitive_of_constant_deRham w hw h
  exact ⟨a,ha,fun t ht p y hy=>hd t ht p y hy⟩

#print axioms OriginalCompactMoserPrimitivityRaw

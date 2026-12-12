import CannasHarness.Chapter07ActualOriginalMoserIsotopy
import CannasHarness.Chapter07ActualOriginalMoserData

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07ActualOriginalMoserData
open CannasHarness.Smooth.Ch07ActualOriginalMoserIsotopy
open CannasHarness.Smooth.Ch07ActualRelativeMoserField

local instance (priority:=10) rawProductChart {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [ChartedSpace E M] : ChartedSpace (E×ℝ) (M×ℝ) := prodChartedSpace E M ℝ ℝ

local instance rawProductManifold {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] :
    IsManifold 𝓘(ℝ,E×ℝ) ∞ (M×ℝ) := by
  have h : IsManifold (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℝ)) ∞ (M×ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h

/-- The genuine original compact data, no supplied isotopy, clock,
time collar, primitive, field or ODE existence. This gate does not
assert the final native pullback identity. -/
theorem ActualOriginalMoserCompleteFlowRaw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [CompactSpace M]
    (w : ℝ→Form E M 2)
    (hw : Form.IsSmoothFamily w (Icc (0:ℝ) 1))
    (h : ∀t∈Icc (0:ℝ) 1, (w t).IsSymplectic ∧ Form.Cohomologous (k:=1) (w t) (w 0)) :
    ∃ (D : ActualOriginalMoserData w) (F : ActualOriginalMoserFlowData w D.forcing),
      (∀ p : M, F.isotopy.atTime 0 p=p) ∧
      (∀ p : M,∀ t∈Icc (0:ℝ) 1,
        F.flow.eval ((p,0),t)=(F.isotopy.atTime t p,t)) ∧
      ∀ p : M,∀ t∈Icc (0:ℝ) 1,∀ v : E,
        Form.eval₂ (w t) p (show E from (F.field.atPoint (p,t)).1) v =
          -Form.eval₁ (D.forcing t) p v := by
  obtain ⟨D⟩ := exists_actual_original_moser_data w hw h
  have hn : ∀t∈timeInterval,(w t).IsNondegenerate := fun t ht=>(h t ht).1.2.2
  obtain ⟨F⟩ := exists_actual_original_moser_complete_flow_data w D.forcing hw D.forcing_smooth hn
  refine ⟨D,F,F.isotopy.starts,fun p _ ht=>F.original_slice p ht,?_⟩
  intro p t ht v
  have hV := congrArg Prod.fst (F.original_field (p,t) ht)
  rw [hV]
  exact (relativeMoserField_contraction_and_unique w D.forcing t p (hn t ht)).1 v

#print axioms ActualOriginalMoserCompleteFlowRaw


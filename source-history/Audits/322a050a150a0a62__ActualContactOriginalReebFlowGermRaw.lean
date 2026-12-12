import CannasHarness.Chapter10ActualContactReebFlow

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch10ActualOriginalContactReebChart
open CannasHarness.Smooth.Ch10ActualContactReebFlow

/-- Original contact data only: find a real local defining form and
an actual genuine smooth model flow, so the literal normalized Reeb
equations hold during its true local time evolution. -/
theorem ActualContactOriginalReebFlowGermRaw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (H : ContactStructure E M) (p : M) :
    ∃ (A : ActualOriginalContactReebChart H p) (P : ActualContactReebFlowGerm A),
      ∀ y∈ball (chartAt E p p) P.radii,∀ t∈Ioo (-P.radii) P.radii,
        let γ : ℝ→E := fun s=>P.flow.eval (y,s)
        γ t∈A.modelDomain ∧
        A.definingForm.inChart p (γ t) ![deriv γ t]=1 ∧
        ∀ v : E,extDeriv (A.definingForm.inChart p) (γ t) ![deriv γ t,v]=0 := by
  obtain ⟨A⟩ := exists_actual_original_contact_reeb_chart H p
  obtain ⟨P⟩ := exists_actual_contact_reeb_flow_germ A
  exact ⟨A,P,fun y hy t ht=>⟨P.local_in_model (P.flow_stays y hy t ht),
    actual_contact_reeb_flow_normalized_time P hy ht⟩⟩

#print axioms ActualContactOriginalReebFlowGermRaw


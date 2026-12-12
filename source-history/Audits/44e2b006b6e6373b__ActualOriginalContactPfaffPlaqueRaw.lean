import CannasHarness.Chapter10ActualContactPlaqueSymplectic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch10ActualOriginalContactReebChart
open CannasHarness.Smooth.Ch10ActualContactReebFlow
open CannasHarness.Smooth.Ch10ActualContactReebFlowbox
open CannasHarness.Smooth.Ch10ActualFlowboxExteriorData
open CannasHarness.Smooth.Ch10ActualContactPfaffProduct
open CannasHarness.Smooth.Ch10ActualContactPlaqueSymplectic
open CannasHarness.Smooth.Ch30ActualCircleCoupling

/-- Original contact assumptions only, with an actual normalized
flowbox, Pfaff product, and genuinely symplectic transverse plaque. -/
theorem ActualOriginalContactPfaffPlaqueRaw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (H : ContactStructure E M) (p : M) :
    ∃ (A : ActualOriginalContactReebChart H p) (P : ActualContactReebFlowGerm A)
      (Q : ActualOriginalReebFlowbox P) (r : ℝ),0<r ∧
        ball (0:ActualReebPlaque A) r×ˢIoo (-r) r⊆Q.chart.source ∧
        actualReebPlaqueOne P 0=0 ∧
        ContDiffOn ℝ ∞ (extDeriv (actualReebPlaqueOne P)) (ball 0 r) ∧
        (∀ x∈ball (0:ActualReebPlaque A) r,
          actualNativeLeftNondegenerate (extDeriv (actualReebPlaqueOne P) x) ∧
          extDeriv (extDeriv (actualReebPlaqueOne P)) x=0) ∧
        ∀ z∈ball (0:ActualReebPlaque A) r×ˢIoo (-r) r,∀ v : ActualReebPlaque A×ℝ,
          actualReebFlowboxPfaff P z ![v]=actualReebPlaqueOne P z.1 ![v.1]+v.2 := by
  obtain ⟨A⟩ := exists_actual_original_contact_reeb_chart H p
  obtain ⟨P⟩ := exists_actual_contact_reeb_flow_germ A
  obtain ⟨Q⟩ := exists_actual_original_reeb_flowbox P
  obtain ⟨d,hd,hR⟩ := actual_reeb_flowbox_contains_original_rectangle Q
  obtain ⟨r,hr,hrd,hs,hB⟩ := actual_reeb_plaque_symplectic_at_nearby_points Q hd hR
  have hRD : ball (0:ActualReebPlaque A) r×ˢIoo (-r) r⊆
      ball (0:ActualReebPlaque A) d×ˢIoo (-d) d :=
    Set.prod_mono (ball_subset_ball hrd) (Ioo_subset_Ioo (neg_le_neg hrd) hrd)
  have hrQ : ball (0:ActualReebPlaque A) r×ˢIoo (-r) r⊆Q.chart.source := hRD.trans hR
  exact ⟨A,P,Q,r,hr,hrQ,actual_reeb_plaque_origin_zero P,hs,hB,
    actual_reeb_pfaff_product_on_rectangle Q hr hrQ⟩

#print axioms ActualOriginalContactPfaffPlaqueRaw


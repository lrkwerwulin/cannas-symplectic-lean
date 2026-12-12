import CannasHarness.CodexAIGCSelectedStatements
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09ImmersionChartData
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

/-- An actual open coordinate domain for the original immersion. -/
def domain (S : ClosedSubmanifold F N E M) (p : N) : Set F :=
  (chartAt F p).target ∩ (chartAt F p).symm ⁻¹'
    (S.inclusion ⁻¹' (chartAt E (S.inclusion p)).source)

def coordinate (S : ClosedSubmanifold F N E M) (p : N) : F→E :=
  (chartAt E (S.inclusion p)) ∘ S.inclusion ∘ (chartAt F p).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem domain_open (S : ClosedSubmanifold F N E M) (p : N) : IsOpen (domain S p) :=
  (chartAt F p).isOpen_inter_preimage_symm
    ((chartAt E (S.inclusion p)).open_source.preimage S.closedEmbedding.1.1.continuous)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem center_mem_domain (S : ClosedSubmanifold F N E M) (p : N) :
    (chartAt F p) p∈domain S p := by
  refine ⟨mem_chart_target F p,?_⟩
  change S.inclusion ((chartAt F p).symm ((chartAt F p) p))∈(chartAt E (S.inclusion p)).source
  rw [(chartAt F p).left_inv (mem_chart_source F p)]
  exact mem_chart_source E (S.inclusion p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem coordinate_smooth (S : ClosedSubmanifold F N E M) (p : N) :
    ContDiffOn ℝ ∞ (coordinate S p) (domain S p) := by
  have hN : ContMDiffOn IF IF ∞ (chartAt F p).symm (domain S p) :=
    (contMDiffOn_chart_symm (I := IF) (x := p)).mono inter_subset_left
  have hi : ContMDiffOn IF IE ∞ (S.inclusion ∘ (chartAt F p).symm) (domain S p) :=
    S.closedEmbedding.1.1.comp_contMDiffOn hN
  have h : ContMDiffOn IF IE ∞ (coordinate S p) (domain S p) :=
    (contMDiffOn_chart (I := IE) (x := S.inclusion p)).comp hi (fun _ hx=>hx.2)
  exact contMDiffOn_iff_contDiffOn.mp h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem coordinate_hasFDerivAt (S : ClosedSubmanifold F N E M) (p : N) :
    HasFDerivAt (coordinate S p)
      (show F→L[ℝ] E from mfderiv IF IE S.inclusion p) ((chartAt F p) p) := by
  have hi : MDifferentiableAt IF IE S.inclusion p :=
    S.closedEmbedding.1.1.mdifferentiableAt (by simp)
  have h := hi.hasMFDerivAt.2
  simpa only [coordinate,writtenInExtChartAt,extChartAt_coe,extChartAt_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,range_id,
    Function.comp_id,Function.id_comp,hasFDerivWithinAt_univ] using h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem coordinate_derivative_injective (S : ClosedSubmanifold F N E M) (p : N) :
    Function.Injective (fderiv ℝ (coordinate S p) ((chartAt F p) p)) := by
  rw [(coordinate_hasFDerivAt S p).fderiv]
  exact S.closedEmbedding.1.2 p

#print axioms domain_open
#print axioms coordinate_smooth
#print axioms coordinate_hasFDerivAt
#print axioms coordinate_derivative_injective
end CannasHarness.Smooth.Ch09ImmersionChartData

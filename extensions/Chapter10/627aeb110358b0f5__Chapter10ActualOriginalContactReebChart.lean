import CannasHarness.Chapter10ActualLocalReebModel

/-! Actual local Reeb data from only the original contact
hyperplane field. The chart, its defining one-form, the chart
regular neighborhood and all Reeb equations are derived. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Filter Topology Function Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualOriginalContactReebChart
open Ch10ActualLocalReebModel Ch10GrayNativeContactCoordinates Ch10GrayRankOneSolver
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

structure ActualOriginalContactReebChart (H : ContactStructure E M) (p : M) where
  manifoldDomain : Set M
  domain_open : IsOpen manifoldDomain
  center_mem : p∈manifoldDomain
  definingForm : Form E M 1
  defining : IsDefiningFormOn H.hyperplanes definingForm manifoldDomain
  modelDomain : Set E
  model_open : IsOpen modelDomain
  model_center_mem : chartAt E p p∈modelDomain
  model_in_domain : modelDomain⊆(chartAt E p).target∩(chartAt E p).symm ⁻¹' manifoldDomain
  reebField : E→E
  reeb_smooth : ContDiffOn ℝ ∞ reebField modelDomain
  reeb_normalization : ∀ y∈modelDomain,definingForm.inChart p y ![reebField y]=1
  reeb_exterior_null : ∀ y∈modelDomain,∀ v : E,
    extDeriv (definingForm.inChart p) y ![reebField y,v]=0
  model_regular : ∀ y∈modelDomain,RegularPair (chartCovector definingForm p y)
    (dCoordinate (chartCovector definingForm p) y)

/-- Initial exact original hypothesis of Cannas 10.4, no chosen
defining form, Reeb field, contact coordinates or global coorientation. -/
theorem exists_actual_original_contact_reeb_chart (H : ContactStructure E M) (p : M) :
    Nonempty (ActualOriginalContactReebChart H p) := by
  obtain ⟨U,hU,hp,α,hα⟩ := H.locally_defined p
  let c := chartAt E p
  let V := c.target∩c.symm ⁻¹' U
  let a := chartCovector α p
  have hV : IsOpen V := c.isOpen_inter_preimage_symm hU
  have hSrc : p∈c.source := mem_chart_source E p
  have hPV : c p∈V := by
    refine ⟨c.map_source hSrc,?_⟩
    change c.symm (c p)∈U
    rwa [c.left_inv hSrc]
  have ha : ContDiffOn ℝ ∞ a V := chartCovector_contDiffOn α hα.1 p
  have hCenter : RegularPair (a (c p)) (dCoordinate a (c p)) :=
    chartCovector_regularPair H hU α hα p hp
  obtain ⟨W,hW,hPW,hWV,hReeb,hData⟩ := exists_actual_model_reeb_germ a hV ha hPV hCenter
  let R := fun y=>reeb (a y) (dCoordinate a y)
  refine ⟨⟨U,hU,hp,α,hα,W,hW,hPW,hWV,R,hReeb,?_,?_,?_⟩⟩
  · intro y hy
    exact (unbundleOne_apply (α.inChart p y) (R y)).symm.trans (hData y hy).1
  · intro y hy v
    have hd := ((hα.1 p).contDiffAt (hV.mem_nhds (hWV hy))).differentiableAt (by simp)
    exact (dCoordinate_unbundleOne_eq_extDeriv (α.inChart p) hd (R y) v).symm.trans
      ((hData y hy).2.1 v)
  · exact fun y hy=>(hData y hy).2.2

#print axioms exists_actual_original_contact_reeb_chart
end CannasHarness.Smooth.Ch10ActualOriginalContactReebChart


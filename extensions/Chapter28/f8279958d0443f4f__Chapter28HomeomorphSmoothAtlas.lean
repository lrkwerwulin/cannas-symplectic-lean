import Mathlib.Geometry.Manifold.Diffeomorph

/-! Transport a boundaryless native smooth atlas along a genuine homeomorphism.
The original topology is not replaced. Every chart and transition is explicit.
This helper does not assert that a quotient projection is smooth. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28HomeomorphSmoothAtlas
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M Q : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace Q]
local notation "I" => 𝓘(ℝ,E)

/-- Literal pullback of the preferred original chart. -/
def pulledChart (h : Q ≃ₜ M) (q : Q) : OpenPartialHomeomorph Q E :=
  h.toOpenPartialHomeomorph.trans (chartAt E (h q))

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Explicit overlap identity, with its actual source domain. -/
theorem pulledChart_transition (h : Q ≃ₜ M) (q r : Q) :
    let e := (pulledChart (E := E) h q).symm.trans (pulledChart (E := E) h r)
    let f := (chartAt E (h q)).symm.trans (chartAt E (h r))
    e.source ⊆ f.source ∧ EqOn e f e.source := by
  dsimp only
  constructor
  · intro x hx
    change x ∈ (pulledChart (E := E) h q).target ∧ (pulledChart (E := E) h q).symm x ∈ (pulledChart (E := E) h r).source at hx
    change x ∈ (chartAt E (h q)).target ∧ (chartAt E (h q)).symm x ∈ (chartAt E (h r)).source
    constructor
    · exact hx.1.1
    · have hm : h (h.symm ((chartAt E (h q)).symm x)) ∈ (chartAt E (h r)).source := hx.2.2
      simpa only [h.apply_symm_apply] using hm
  · intro x _
    change (chartAt E (h r)) (h (h.symm ((chartAt E (h q)).symm x))) = _
    rw [h.apply_symm_apply]
    rfl

/-- Native C∞ overlap, derived from the original manifold transitions. -/
theorem pulledChart_transition_smooth (h : Q ≃ₜ M) (q r : Q) :
    ContDiffOn ℝ ∞ ((pulledChart (E := E) h q).symm.trans (pulledChart (E := E) h r))
      ((pulledChart (E := E) h q).symm.trans (pulledChart (E := E) h r)).source := by
  obtain ⟨hSub,hEq⟩ := pulledChart_transition (E := E) h q r
  have hOrig : ContMDiffOn I I ∞ ((chartAt E (h q)).symm.trans (chartAt E (h r)))
      ((chartAt E (h q)).symm.trans (chartAt E (h r))).source :=
    contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono (fun _ hx ↦ hx.1)) (fun _ hx ↦ hx.2)
  exact (hOrig.contDiffOn.mono hSub).congr hEq

/-- No change to Q's topology: use the proved pulled-chart overlaps. -/
@[implicit_reducible]
def pulledChartedSpace (h : Q ≃ₜ M) : ChartedSpace E Q where
  atlas := range (pulledChart (E := E) h)
  chartAt := pulledChart (E := E) h
  mem_chart_source q := ⟨mem_univ _,mem_chart_source E (h q)⟩
  chart_mem_atlas q := mem_range_self q

/-- The explicit pulled charts define an actual native C∞ manifold. -/
theorem pulled_isManifold (h : Q ≃ₜ M) :
    letI := pulledChartedSpace (E := E) h
    IsManifold I ∞ Q := by
  letI := pulledChartedSpace (E := E) h
  apply isManifold_of_contDiffOn I ∞ Q
  intro e e' he he'
  obtain ⟨q,rfl⟩ := he
  obtain ⟨r,rfl⟩ := he'
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, range_id, preimage_id, inter_univ] using
    pulledChart_transition_smooth (E := E) h q r

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Forward identification is native C∞ for the constructed atlas. -/
theorem pulled_forward_smooth (h : Q ≃ₜ M) :
    letI := pulledChartedSpace (E := E) h
    ContMDiff I I ∞ h := by
  letI := pulledChartedSpace (E := E) h
  intro q
  apply contMDiffAt_iff.mpr
  refine ⟨h.continuous.continuousAt,?_⟩
  have ht : (chartAt E (h q)).target ∈ 𝓝 (chartAt E (h q) (h q)) := chart_target_mem_nhds E (h q)
  have heq : (extChartAt I (h q) ∘ h ∘ (extChartAt I q).symm) =ᶠ[𝓝 (extChartAt I q q)] id := by
    filter_upwards [ht] with x hx
    change (chartAt E (h q)) (h (h.symm ((chartAt E (h q)).symm x))) = x
    rw [h.apply_symm_apply,(chartAt E (h q)).right_inv hx]
  exact contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq (heq.filter_mono inf_le_left) heq.self_of_nhds

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Inverse identification is native C∞, not only a continuous inverse. -/
theorem pulled_inverse_smooth (h : Q ≃ₜ M) :
    letI := pulledChartedSpace (E := E) h
    ContMDiff I I ∞ h.symm := by
  letI := pulledChartedSpace (E := E) h
  intro x
  apply contMDiffAt_iff.mpr
  refine ⟨h.symm.continuous.continuousAt,?_⟩
  have ht : (chartAt E x).target ∈ 𝓝 (chartAt E x x) := chart_target_mem_nhds E x
  have heq : (extChartAt I (h.symm x) ∘ h.symm ∘ (extChartAt I x).symm) =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [ht] with y hy
    change (chartAt E (h (h.symm x))) (h (h.symm ((chartAt E x).symm y))) = y
    rw [h.apply_symm_apply,h.apply_symm_apply,(chartAt E x).right_inv hy]
  exact contDiffAt_id.contDiffWithinAt.congr_of_eventuallyEq (heq.filter_mono inf_le_left) heq.self_of_nhds

/-- The native diffeomorphism preserves exactly the original homeomorphism. -/
def pulledDiffeomorph (h : Q ≃ₜ M) :
    letI := pulledChartedSpace (E := E) h
    Diffeomorph I I Q M ∞ := by
  letI := pulledChartedSpace (E := E) h
  exact {h.toEquiv with
    contMDiff_toFun := pulled_forward_smooth (E := E) h
    contMDiff_invFun := pulled_inverse_smooth (E := E) h}

end CannasHarness.Chapter28HomeomorphSmoothAtlas

import CannasHarness.NativeJointActionChartAdapter

noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace CannasHarness.NativeDelzant

variable {F E G M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace F G] [IsManifold (𝓘(ℝ,F)) 1 G]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓘(ℝ,E)) 1 M]

/-- Changing the parameter chart does not change the differentiated
spatial slice. This glues the local continuity to all parameters. -/
theorem joint_action_spatial_fderiv_continuousOn (A : G × M → M)
    (hA : ContMDiff (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,E))) (𝓘(ℝ,E)) 1 A)
    (p : M) (V : Set M) (hopen : IsOpen V)
    (hV : V ⊆ (chartAt E p).source)
    (hAV : ∀ t : G, ∀ x ∈ V, A (t,x) ∈ (chartAt E p).source) :
    ContinuousOn
      (fun a : G × E => fderiv ℝ
        (fun y : E => chartAt E p (A (a.1, (chartAt E p).symm y))) a.2)
      ((univ : Set G) ×ˢ (chartAt E p '' V)) := by
  let c := chartAt E p
  let B := c '' V
  apply continuousOn_of_locally_continuousOn
  rintro ⟨g,x⟩ hx
  let e := chartAt F g
  let S : Set (G × E) := e.source ×ˢ (univ : Set E)
  have hg := mem_chart_source F g
  refine ⟨S, e.open_source.prod isOpen_univ, ⟨hg,mem_univ x⟩, ?_⟩
  let W : Set (G × E) := ((univ : Set G) ×ˢ B) ∩ S
  have he : ContinuousOn (fun a : G × E => e a.1) W :=
    e.continuousOn.comp continuous_fst.continuousOn (fun _ ha => ha.2.1)
  have hi : MapsTo (fun a : G × E => (e a.1,a.2)) W (e.target ×ˢ B) :=
    fun _ ha => ⟨e.map_source ha.2.1,ha.1.2⟩
  have hw := (joint_action_chart_continuousOn_spatial A hA g p V hopen hV hAV).comp
    (he.prodMk continuous_snd.continuousOn) hi
  refine hw.congr ?_
  intro a ha
  change fderiv ℝ (fun y : E => c (A (a.1,c.symm y))) a.2 =
    fderiv ℝ (fun y : E => c (A (e.symm (e a.1),c.symm y))) a.2
  rw [e.left_inv ha.2.1]

end CannasHarness.NativeDelzant

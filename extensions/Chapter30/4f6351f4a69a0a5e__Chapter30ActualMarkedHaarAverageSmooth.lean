import CannasHarness.Chapter30ActualMarkedHaarAverage
import CannasHarness.Chapter30NativeCompactParameterVectorAverage

/-! Transfer the exact verified smooth compact integration to the
same genuine pair of marked tangent bundle charts, then recognize
the actual integrated total space map. This starts from a given
smooth fibrewise-linear map, not a smooth choice from pointwise jets. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

noncomputable section
open Set Function Bundle Topology MeasureTheory Filter
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualMarkedBundles
open CannasHarness.Smooth.Ch30ActualCircleCoupling

section InBaseChart
variable {P X D G F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace X] [ChartedSpace P X] [IsManifold 𝓘(ℝ,P) ∞ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [IsManifold 𝓘(ℝ,D) ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local notation "IX" => 𝓘(ℝ,P)
local notation "IG" => 𝓘(ℝ,D)
local notation "IF" => 𝓘(ℝ,F)

/-- A true manifold version of the previously verified Euclidean
spatial integration theorem. Each source point uses a genuine
base chart, but the compact parameter ranges over the same entire G. -/
theorem actual_native_groupParameter_integral_contMDiffOn
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ = 1)
    (U : Set X) (hU : IsOpen U) (f : G×X→F)
    (hf : ContMDiffOn ((IG).prod IX) IF ∞ f ((univ : Set G) ×ˢ U)) :
    ContMDiffOn IX IF ∞ (fun x ↦ ∫ g : G, f (g,x) ∂ν) U := by
  intro x hx
  let e := chartAt P x
  let V := e.target ∩ e.symm ⁻¹' U
  let T := e.source ∩ U
  let u : P×G→F := fun q ↦ f (q.2,e.symm q.1)
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hU
  have he : ContMDiffOn IX IX ∞ e.symm e.target := contMDiffOn_chart_symm (I:=IX) (n:=∞) (x:=x)
  have hu : ContMDiffOn ((IX).prod IG) IF ∞ u (V ×ˢ (univ : Set G)) :=
    hf.comp (contMDiffOn_snd.prodMk (he.comp contMDiffOn_fst (fun _ hq ↦ hq.1.1)))
      (fun _ hq ↦ ⟨mem_univ _,hq.1.2⟩)
  have hIntegral : ContMDiffOn IX IF ∞ (fun y ↦ ∫ g : G, u (y,g) ∂ν) V :=
    (native_joint_family_compact_average_contDiffOn ν hν u V hV hu).contMDiffOn
  have heFront : ContMDiffOn IX IX ∞ e e.source := contMDiffOn_chart (I:=IX) (n:=∞) (x:=x)
  have hMap : MapsTo e T V := by
    intro y hy
    refine ⟨e.map_source hy.1,?_⟩
    change e.symm (e y) ∈ U
    rw [e.left_inv hy.1]
    exact hy.2
  have hOut : ContMDiffOn IX IF ∞ (fun y ↦ ∫ g : G, f (g,y) ∂ν) T := by
    apply (hIntegral.comp (heFront.mono inter_subset_left) hMap).congr
    intro y hy
    have heq : e.symm (e y) = y := e.left_inv hy.1
    exact integral_congr_ae <| Eventually.of_forall fun g ↦ congrArg (fun t : X ↦ f (g,t)) heq.symm
  exact (hOut.contMDiffAt ((e.open_source.inter hU).mem_nhds ⟨mem_chart_source P x,hx⟩)).contMDiffWithinAt

end InBaseChart

variable {D G W Z E M F N : Type} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [IsManifold 𝓘(ℝ,W) ∞ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N] [CompleteSpace F]
local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)
local notation "IN" => 𝓘(ℝ,F)

/-- Where two genuine trivializations overlap, read the genuine
average in those exact coordinates. The actual returned point is
the original z, so the target chart can be fixed for all g. -/
theorem actual_markedHaarAverage_inCharts_contMDiffOn
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ = 1)
    (e₀ : Bundle.Trivialization E (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₀→Z))
    (e₁ : Bundle.Trivialization F (Bundle.TotalSpace.proj : ActualMarkedTangentBundle i₁→Z))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁] :
    ContMDiffOn ((IZ).prod IM) IN ∞
      (fun q : Z×E ↦ (e₁ (actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L ν
        (e₀.toOpenPartialHomeomorph.symm q))).2)
      ((e₀.baseSet ∩ e₁.baseSet) ×ˢ (univ : Set E)) := by
  let U : Set (Z×E) := (e₀.baseSet ∩ e₁.baseSet) ×ˢ univ
  let f : G×(Z×E)→F := fun q ↦
    (e₁ (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L (q.1,e₀.toOpenPartialHomeomorph.symm q.2))).2
  have hU : IsOpen U := (e₀.open_baseSet.inter e₁.open_baseSet).prod isOpen_univ
  have hf : ContMDiffOn ((IG).prod ((IZ).prod IM)) IN ∞ f ((univ : Set G) ×ˢ U) :=
    (actual_markedHaarBundleIntegrand_inCharts_contMDiffOn a b₀ b₁ i₀ i₁ L he₀ he₁ hL e₀ e₁).mono
      (fun q hq ↦ hq.2.1)
  have hProd : IsManifold ((IZ).prod IM) ∞ (Z×E) :=
    IsManifold.prod (I:=IZ) (I':=IM) Z E
  letI : ChartedSpace (W×E) (Z×E) := prodChartedSpace W Z E E
  letI : IsManifold 𝓘(ℝ,W×E) ∞ (Z×E) := by
    rw [modelWithCornersSelf_prod]
    exact hProd
  have hf' : ContMDiffOn ((IG).prod 𝓘(ℝ,W×E)) IN ∞ f ((univ : Set G) ×ˢ U) := by
    rw [modelWithCornersSelf_prod]
    exact hf
  have hInt : ContMDiffOn ((IZ).prod IM) IN ∞ (fun q : Z×E ↦ ∫ g : G, f (g,q) ∂ν) U := by
    simpa only [modelWithCornersSelf_prod] using
      (actual_native_groupParameter_integral_contMDiffOn ν hν U hU f hf')
  apply hInt.congr
  intro q hq
  have ht : (e₀.toOpenPartialHomeomorph.symm q).proj ∈ e₁.baseSet := by
    rw [e₀.proj_symm_apply (e₀.mem_target.mpr hq.1.1)]
    exact hq.1.2
  exact actual_markedHaarAverage_in_targetChart a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν
    (e₀.toOpenPartialHomeomorph.symm q) e₁ ht

/-- Genuine C-infinity smoothness of the actual Haar-averaged map
between the two real marked tangent pullback bundles. -/
theorem actual_markedHaarAverageTotal_contMDiff
    (a : SmoothAction D G W Z) (b₀ : SmoothAction D G E M) (b₁ : SmoothAction D G F N)
    (i₀ : C^∞⟮IZ,Z;IM,M⟯) (i₁ : C^∞⟮IZ,Z;IN,N⟯) (L : Z→E→L[ℝ]F)
    (he₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (he₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (ν : Measure G) [IsFiniteMeasure ν] (hν : ν univ = 1) :
    ContMDiff ((IZ).prod IM) ((IZ).prod IN) ∞ (actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L ν) := by
  intro t
  let z := t.proj
  let e₀ := trivializationAt E ((i₀ : Z→M) *ᵖ (TangentSpace IM)) z
  let e₁ := trivializationAt F ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z
  letI : MemTrivializationAtlas e₀ :=
    ⟨FiberBundle.trivialization_mem_atlas E ((i₀ : Z→M) *ᵖ (TangentSpace IM)) z⟩
  letI : MemTrivializationAtlas e₁ :=
    ⟨FiberBundle.trivialization_mem_atlas F ((i₁ : Z→N) *ᵖ (TangentSpace IN)) z⟩
  let K := actualMarkedHaarAverageTotal a b₀ b₁ i₀ i₁ L ν
  let V : Set (Z×E) := (e₀.baseSet ∩ e₁.baseSet) ×ˢ univ
  let O := e₀.source ∩ e₀ ⁻¹' V
  have h₀ : z ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h₁ : z ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hSource : t ∈ e₀.source := e₀.mem_source.mpr h₀
  have hTarget : K t ∈ e₁.source := e₁.mem_source.mpr h₁
  have ht : t ∈ O := by
    refine ⟨hSource,?_⟩
    change e₀ t ∈ V
    exact ⟨(e₀.proj_toFun t hSource).symm ▸ ⟨h₀,h₁⟩,mem_univ _⟩
  have hO : IsOpen O :=
    e₀.toOpenPartialHomeomorph.isOpen_inter_preimage ((e₀.open_baseSet.inter e₁.open_baseSet).prod isOpen_univ)
  have hChart := actual_markedHaarAverage_inCharts_contMDiffOn a b₀ b₁ i₀ i₁ L he₀ he₁ hL ν hν e₀ e₁
  have hChart' : ContMDiffOn ((IZ).prod IM) IN ∞ (fun p ↦ (e₁ (K p)).2) O := by
    apply (hChart.comp (e₀.contMDiffOn.mono inter_subset_left) (fun _ hp ↦ hp.2)).congr
    intro p hp
    change (e₁ (K p)).2 = (e₁ (K (e₀.toOpenPartialHomeomorph.symm (e₀ p)))).2
    have hinv : e₀.toOpenPartialHomeomorph.symm (e₀ p) = p := e₀.left_inv hp.1
    exact congrArg (fun q : ActualMarkedTangentBundle i₀ ↦ (e₁ (K q)).2) hinv.symm
  apply (e₁.contMDiffAt_iff (f:=K) hTarget).2
  exact ⟨Bundle.contMDiffAt_proj ((i₀ : Z→M) *ᵖ (TangentSpace IM)), hChart'.contMDiffAt (hO.mem_nhds ht)⟩

#print axioms actual_native_groupParameter_integral_contMDiffOn
#print axioms actual_markedHaarAverage_inCharts_contMDiffOn
#print axioms actual_markedHaarAverageTotal_contMDiff
end CannasHarness.Smooth.Ch30ActualMarkedBundles

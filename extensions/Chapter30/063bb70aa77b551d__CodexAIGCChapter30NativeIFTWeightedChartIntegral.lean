import CannasHarness.CodexAIGCChapter30NativePartialChartFormIntegral
import CannasHarness.CodexAIGCChapter30NativeWeightedChartPositiveOverlap

/-! Exact Haar-normalized local integration in the actual weighted
IFT chart. The old compact integral and the constructed chart are
related by literal positive chart transport, not by a chartAt equality. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7400000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {a : NativeCircleAction E M} {p : M} {n k : ℕ}
  {b₀ : Basis (Fin n × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a p b₀)

/-- The actual weighted chart decoded into the old real model by the
chosen positive reference. It is a separate partial homeomorphism. -/
def decodedChart : OpenPartialHomeomorph M E :=
  C.chart.trans (nativeWeightedReference b₀).toHomeomorph.toOpenPartialHomeomorph

theorem decodedChart_source : C.decodedChart.source = C.chart.source := by
  rw [decodedChart,OpenPartialHomeomorph.trans_source,Homeomorph.toOpenPartialHomeomorph_source]
  exact inter_univ _

theorem decodedChart_target :
    C.decodedChart.target = nativeWeightedReference b₀ '' C.chart.target := by
  rw [decodedChart,OpenPartialHomeomorph.trans_target'',Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter]
  rfl

theorem decodedChart_smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.decodedChart C.decodedChart.source := by
  rw [C.decodedChart_source]
  exact (nativeWeightedReference b₀).contDiff.contMDiff.comp_contMDiffOn C.smooth

theorem decodedChart_smooth_inv :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.decodedChart.symm C.decodedChart.target := by
  rw [C.decodedChart_target]
  change ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (C.chart.symm ∘ (nativeWeightedReference b₀).symm)
    (nativeWeightedReference b₀ '' C.chart.target)
  apply C.smooth_inv.comp (nativeWeightedReference b₀).symm.contDiff.contMDiff.contMDiffOn
  rintro _ ⟨x,hx,rfl⟩
  change (nativeWeightedReference b₀).symm (nativeWeightedReference b₀ x) ∈ C.chart.target
  rwa [(nativeWeightedReference b₀).symm_apply_apply]

/-- The actual chosen ordered normalizing frame in the weighted model. -/
def indexedWeightedModelBasis (r : (Fin n × Fin 2) ≃ Fin k) : Basis (Fin k) ℝ (Model n) :=
  (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).toBasis.reindex r

theorem reference_indexedWeightedModelBasis (r : (Fin n × Fin 2) ≃ Fin k) (i : Fin k) :
    nativeWeightedReference b₀ (indexedWeightedModelBasis r i) = (b₀.reindex r) i := by
  rw [indexedWeightedModelBasis,Basis.reindex_apply,Basis.reindex_apply]
  change nativeWeightedReference b₀ (EuclideanSpace.basisFun (Fin n × Fin 2) ℝ (r.symm i)) = _
  rw [EuclideanSpace.basisFun_apply]
  exact nativeWeightedReference_single b₀ (r.symm i)

theorem weightedChartCoefficient_decode
    (r : (Fin n × Fin 2) ≃ Fin k) (A : Form E M k)
    {z : Model n} (hz : z ∈ C.chart.target) :
    partialChartTopCoefficient (b₀.reindex r) C.decodedChart A (nativeWeightedReference b₀ z) =
      Form.pullback (E := Model n) C.chart.symm A z (indexedWeightedModelBasis r) := by
  let R := nativeWeightedReference b₀
  let J := 𝓘(ℝ,E)
  let K := 𝓘(ℝ,Model n)
  let D : Model n →L[ℝ] E := mfderiv K J C.chart.symm z
  have hf := ((C.smooth_inv z hz).contMDiffAt (C.chart.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
  have hg := (R.symm.contDiff.contMDiff (n := ∞) (R z)).mdifferentiableAt (by simp)
  have hG := mfderiv_comp_of_eq hf hg (R.symm_apply_apply z)
  have hD : (mfderiv J K R.symm (R z) : E →L[ℝ] Model n) = R.symm.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact R.symm.toContinuousLinearMap.fderiv
  rw [R.symm_apply_apply] at hG
  change (mfderiv J J C.decodedChart.symm (R z) : E →L[ℝ] E) =
    D.comp (mfderiv J K R.symm (R z)) at hG
  have h' := hG.trans (congrArg D.comp hD)
  change A (C.chart.symm (R.symm (R z))) (fun i =>
    (mfderiv J J C.decodedChart.symm (R z)) ((b₀.reindex r) i)) =
      A (C.chart.symm z) (fun i => D (indexedWeightedModelBasis r i))
  rw [R.symm_apply_apply]
  congr 1
  funext i
  have hR : R.symm ((b₀.reindex r) i) = indexedWeightedModelBasis r i :=
    R.symm_apply_eq.mpr (reference_indexedWeightedModelBasis (b₀ := b₀) r i).symm
  exact (DFunLike.congr_fun h' ((b₀.reindex r) i)).trans (congrArg D hR)

variable [MeasurableSpace E]

/-- A specified Haar normalization: the old frame is given unit
volume by pushing forward the genuine weighted coordinate volume. -/
def weightedReferenceMeasure (b₀ : Basis (Fin n × Fin 2) ℝ E) : Measure E :=
  Measure.map (nativeWeightedReference b₀) (volume : Measure (Model n))

variable [BorelSpace E]

instance weightedReferenceMeasure_isAddHaar (b₀ : Basis (Fin n × Fin 2) ℝ E) :
    Measure.IsAddHaarMeasure (weightedReferenceMeasure b₀) :=
  (nativeWeightedReference b₀).isAddHaarMeasure_map volume

theorem weightedReferenceMeasure_preserving (b₀ : Basis (Fin n × Fin 2) ℝ E) :
    MeasurePreserving (nativeWeightedReference b₀) volume (weightedReferenceMeasure b₀) :=
  ⟨(nativeWeightedReference b₀).continuous.measurable,rfl⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]

/-- Top integration of any true compactly supported chart term in the
prior oriented integration coincides with its actual weighted chart
pullback in the literal standard block basis and weighted measure. -/
theorem compactTopIntegral_weightedChart
    (r : (Fin n × Fin 2) ≃ Fin k) (ho : PositiveAtlas (b₀.reindex r) M)
    (A : Form E M k) (hA : A.IsSmooth) {K : Set M}
    (hK : IsCompact K) (hKC : K ⊆ C.chart.source) (hA0 : ∀ x ∉ K, A x = 0) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex r) A =
      ∫ z in C.chart.target, Form.pullback (E := Model n) C.chart.symm A z (indexedWeightedModelBasis r) := by
  let R := nativeWeightedReference b₀
  let e := chartAt E p
  let μ := weightedReferenceMeasure b₀
  let b := b₀.reindex r
  let d := C.decodedChart
  let V := C.chart.source
  have hd : V ⊆ d.source := by rw [C.decodedChart_source]
  have hV : IsOpen V := C.chart.open_source
  have hm : MeasurableSet (e '' V) := (e.isOpen_image_of_subset_source hV C.old_source).measurableSet
  have hP : ∀ y ∈ e '' V, 0 < (fderiv ℝ (oldToPartialChart p d) y).det := by
    rintro _ ⟨x,hx,rfl⟩
    exact C.positive_transition x hx
  have hI := partialChartIntegral_sameRegion μ b A p d C.decodedChart_smooth
    C.decodedChart_smooth_inv V C.old_source hd hm hP
  have hfull : d '' V = d.target := by
    change C.decodedChart '' C.chart.source = C.decodedChart.target
    rw [← C.decodedChart_source]
    exact d.toPartialEquiv.image_source_eq_target
  have hOld : topFormChartIntegral μ b A p (e '' V) = topFormChartIntegral μ b A p e.target := by
    unfold topFormChartIntegral
    symm
    have heV : e '' V ⊆ e.target := by
      rintro y ⟨x,hx,rfl⟩
      exact e.map_source (C.old_source hx)
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet heV
    intro y hy
    have hAz : A (e.symm y) = 0 := hA0 _ (fun hKx => hy.2 ⟨e.symm y,hKC hKx,e.right_inv hy.1⟩)
    change Form.inChart A p y b = 0
    rw [inChart_eq_zero A p hAz]
    rfl
  have hAint := compactTopIntegral_eq_singleChart μ b ho A hA p hK (hKC.trans C.old_source) hA0
  rw [hfull,hOld,C.decodedChart_target] at hI
  rw [hAint,← hI,(weightedReferenceMeasure_preserving b₀).setIntegral_image_emb
    R.toHomeomorph.measurableEmbedding]
  exact setIntegral_congr_fun C.chart.open_target.measurableSet
    (fun _ hz => C.weightedChartCoefficient_decode r A hz)

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

import CannasHarness.Chapter05VolumeCoordinateMeasure
import Mathlib.Topology.Compactness.Lindelof

/-! A genuine global Borel volume measure: disjoint countable
coordinate cover, exact agreement on every coordinate patch,
uniqueness, and positive measure of every nonempty open set. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch05VolumeRecurrence
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [MeasurableSpace M] [BorelSpace M]
local notation "V" => Eu n

def HasNativeChartVolume (w : NativeVolumeDensity n M) (μ : Measure M) : Prop :=
  ∀ (p : M) (B : Set M), MeasurableSet B → B⊆(chartAt V p).source →
    μ B=localChartVolume w p B

omit [MeasurableSpace M] [BorelSpace M] in
theorem native_countable_chart_cover [LindelofSpace M] [Nonempty M] :
    ∃ p : ℕ→M, (⋃ j, (chartAt V (p j)).source)=univ := by
  let c : M→Set M := fun q => (chartAt V q).source
  have hc : (univ : Set M) ⊆ ⋃ q, c q :=
    fun q _ => mem_iUnion.mpr ⟨q,mem_chart_source V q⟩
  obtain ⟨p,hp⟩ := isLindelof_univ.indexed_countable_subcover c
    (fun q => (chartAt V q).open_source) hc
  exact ⟨p,eq_univ_of_univ_subset hp⟩

theorem measure_split_disjointed_univ {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {U : ℕ→Set X} (hU : ∀ j,MeasurableSet (U j))
    (hCover : (⋃j,U j)=univ) (B : Set X) (hB : MeasurableSet B) :
    μ B = ∑' j, μ (B ∩ disjointed U j) := by
  have hParts : (⋃ j, B ∩ disjointed U j)=B := by
    rw [← inter_iUnion,iUnion_disjointed,hCover,inter_univ]
  exact (congrArg μ hParts.symm).trans
    (measure_iUnion (pairwise_disjoint_mono (disjoint_disjointed U)
      (fun j=>inter_subset_right)) (fun j=>hB.inter (MeasurableSet.disjointed hU j)))

variable [IsManifold 𝓘(ℝ,Eu n) ∞ M]

theorem countable_chart_volume_exists (w : NativeVolumeDensity n M)
    (p : ℕ→M) (hp : (⋃ j, (chartAt V (p j)).source)=univ) :
    ∃ μ : Measure M, HasNativeChartVolume w μ := by
  let U : ℕ→Set M := fun j => (chartAt V (p j)).source
  let D := disjointed U
  let μ : Measure M := Measure.sum (fun j => (localChartVolume w (p j)).restrict (D j))
  have hU (j : ℕ) : MeasurableSet (U j) := (chartAt V (p j)).open_source.measurableSet
  refine ⟨μ,fun q B hB hq=>?_⟩
  unfold μ
  rw [Measure.sum_apply _ hB,measure_split_disjointed_univ (localChartVolume w q) hU hp B hB]
  apply tsum_congr
  intro j
  rw [Measure.restrict_apply hB]
  exact native_volume_chart_overlap w (p j) q _ (hB.inter (MeasurableSet.disjointed hU j))
    (inter_subset_right.trans (disjointed_le U j)) (inter_subset_left.trans hq)

theorem native_chart_volume_exists [LindelofSpace M] (w : NativeVolumeDensity n M) :
    ∃ μ : Measure M, HasNativeChartVolume w μ := by
  cases isEmpty_or_nonempty M with
  | inl _ => exact ⟨0,fun p=>isEmptyElim p⟩
  | inr h =>
    letI := h
    obtain ⟨p,hp⟩ := native_countable_chart_cover (n:=n) (M:=M)
    exact countable_chart_volume_exists w p hp

def nativeVolumeMeasure [LindelofSpace M] (w : NativeVolumeDensity n M) : Measure M :=
  Classical.choose (native_chart_volume_exists w)

theorem nativeVolumeMeasure_compatible [LindelofSpace M] (w : NativeVolumeDensity n M) :
    HasNativeChartVolume w (nativeVolumeMeasure w) := Classical.choose_spec (native_chart_volume_exists w)

omit [IsManifold 𝓘(ℝ,Eu n) ∞ M] in
theorem measure_unique_by_native_volume_charts [LindelofSpace M] (w : NativeVolumeDensity n M)
    {μ ν : Measure M} (hμ : HasNativeChartVolume w μ) (hν : HasNativeChartVolume w ν) :
    μ=ν := by
  apply Measure.ext
  intro B hB
  cases isEmpty_or_nonempty M with
  | inl h =>
    letI := h
    rw [eq_empty_of_isEmpty B,measure_empty,measure_empty]
  | inr h =>
    letI := h
    obtain ⟨p,hp⟩ := native_countable_chart_cover (n:=n) (M:=M)
    let U : ℕ→Set M := fun j => (chartAt V (p j)).source
    have hU (j:ℕ) : MeasurableSet (U j) := (chartAt V (p j)).open_source.measurableSet
    rw [measure_split_disjointed_univ μ hU hp B hB,
      measure_split_disjointed_univ ν hU hp B hB]
    apply tsum_congr
    intro j
    have hJ : B∩disjointed U j⊆(chartAt V (p j)).source :=
      inter_subset_right.trans (disjointed_le U j)
    have hM : MeasurableSet (B∩disjointed U j) := hB.inter (MeasurableSet.disjointed hU j)
    exact (hμ (p j) _ hM hJ).trans (hν (p j) _ hM hJ).symm

theorem nativeVolumeMeasure_chart_formula [LindelofSpace M] (w : NativeVolumeDensity n M)
    (p : M) (B : Set M) (hB : MeasurableSet B) (hBC : B⊆(chartAt V p).source) :
    nativeVolumeMeasure w B =
      ∫⁻ y in (chartAt V p) '' B, ENNReal.ofReal (chartVolumeDensity w p y) ∂volume := by
  rw [nativeVolumeMeasure_compatible w p B hB hBC,localChartVolume_apply w p B hB hBC]
  apply setLIntegral_congr_fun (native_volume_chart_image_measurable p hB hBC)
  rintro _ ⟨x,hx,rfl⟩
  exact measurableChartVolumeDensity_on w p ((chartAt V p).map_source (hBC hx))

theorem nativeVolumeMeasure_pos_open [LindelofSpace M] (w : NativeVolumeDensity n M)
    {O : Set M} (hO : IsOpen O) (hOn : O.Nonempty) : 0<nativeVolumeMeasure w O := by
  obtain ⟨p,hp⟩ := hOn
  let c := chartAt V p
  let B := O∩c.source
  have hBo : IsOpen B := hO.inter c.open_source
  have hBn : p∈B := ⟨hp,mem_chart_source V p⟩
  let U := c '' B
  have hU : IsOpen U := c.isOpen_image_of_subset_source hBo inter_subset_right
  have hUn : U.Nonempty := ⟨c p,⟨p,hBn,rfl⟩⟩
  refine lt_of_lt_of_le ?_ (measure_mono (inter_subset_left : B⊆O))
  rw [nativeVolumeMeasure_compatible w p B hBo.measurableSet inter_subset_right,
    localChartVolume_apply w p B hBo.measurableSet inter_subset_right]
  apply (setLIntegral_pos_iff (measurableChartVolumeDensity_measurable w p)).2
  have hS : Function.support (measurableChartVolumeDensity w p) ∩ U=U := by
    apply inter_eq_right.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hx' := c.map_source hx.2
    change measurableChartVolumeDensity w p (c x) ≠ 0
    rw [measurableChartVolumeDensity_on w p hx']
    exact (ENNReal.ofReal_pos.mpr (chartVolumeDensity_pos w p hx')).ne'
  rw [hS]
  exact pos_iff_ne_zero.mpr (hU.measure_ne_zero volume hUn)

#print axioms countable_chart_volume_exists
#print axioms native_chart_volume_exists
#print axioms measure_unique_by_native_volume_charts
#print axioms nativeVolumeMeasure_chart_formula
#print axioms nativeVolumeMeasure_pos_open
end CannasHarness.Smooth.Ch05VolumeRecurrence

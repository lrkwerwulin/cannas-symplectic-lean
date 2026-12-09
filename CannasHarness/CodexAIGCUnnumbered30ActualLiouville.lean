import CannasHarness.CodexAIGCUnnumbered30RealVertexAtlas
import CannasHarness.CodexAIGCUnnumbered30AtlasVolume

/-! Actual atlas volume bundled as the original textbook Liouville measure. -/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant

open Set Filter Topology ChartedSpace MeasureTheory CannasHarness.Smooth
open scoped ContDiff Manifold

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "E₀" => (Fin n → ℂ)
local notation "R₀" => RealCoordinates (2 * n)
local notation "Q₀" => ch29KernelOrbitQuotient v bounds

local instance ch30ActualLiouvilleBorelMeasurable : MeasurableSpace (ch29KernelOrbitQuotient v bounds) := borel _
local instance ch30ActualLiouvilleBorelSpace : BorelSpace (ch29KernelOrbitQuotient v bounds) := ⟨rfl⟩

/-- Old atlas volume of the image of a Borel subset of a real-coordinate
chart target, in textbook Euclidean normalization. -/
theorem ch30AtlasVolume_realChart_image
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) (U : Set R₀)
    (hU : MeasurableSet U) (hUT : U ⊆ (ch30RealVertexChart c).target) :
    ch30AtlasVolume hD hF ((ch30RealVertexChart c).symm '' U) = volume U := by
  classical
  let C := ch29VertexPartialHomeomorph c
  let e := ch30RealCoordinateEquiv n
  let S := e ⁻¹' U
  let R := C ⁻¹' S ∩ C.source
  have hS : MeasurableSet S := e.continuous.measurable hU
  have hST : S ⊆ C.target := by
    intro w hw
    have hh := hUT hw
    rw [ch30RealVertexChart_target] at hh
    change e.symm (e w) ∈ C.target at hh
    rwa [e.symm_apply_apply] at hh
  have hIm : (ch30RealVertexChart c).symm '' U = R := by
    ext q
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' := hUT hy
      rw [ch30RealVertexChart_target] at hy'
      have hyT : e.symm y ∈ C.target := hy'
      change C (C.symm (e.symm y)) ∈ S ∧ C.symm (e.symm y) ∈ C.source
      refine ⟨?_, C.map_target hyT⟩
      change e (C (C.symm (e.symm y))) ∈ U
      rw [C.right_inv hyT, e.apply_symm_apply]
      exact hy
    · rintro ⟨hq,hqs⟩
      refine ⟨e (C q), hq, ?_⟩
      change C.symm (e.symm (e (C q))) = q
      rw [e.symm_apply_apply, C.left_inv hqs]
  have hR : MeasurableSet R := by
    let g : Q₀ → E₀ := C.source.piecewise C (fun _ ↦ 0)
    have hg : Measurable g :=
      C.continuousOn.measurable_piecewise continuous_zero.continuousOn C.open_source.measurableSet
    have h' : R = g ⁻¹' S ∩ C.source := by
      ext q
      by_cases hq : q ∈ C.source <;> simp [R,g,hq]
    rw [h']
    exact (hg hS).inter C.open_source.measurableSet
  have hPre : C.symm ⁻¹' R ∩ C.target = S := by
    ext w
    constructor
    · rintro ⟨hw,hwT⟩
      have hw' : C (C.symm w) ∈ S := hw.1
      rwa [C.right_inv hwT] at hw'
    · intro hw
      have hwT := hST hw
      refine ⟨⟨?_, C.map_target hwT⟩, hwT⟩
      change C (C.symm w) ∈ S
      rwa [C.right_inv hwT]
  let μ := ch30AtlasVolume hD hF
  have hμR : μ R = (μ.restrict C.source) R := by
    rw [Measure.restrict_apply' C.open_source.measurableSet,
      inter_eq_left.mpr (show R ⊆ C.source from Set.inter_subset_right)]
  have han : AEMeasurable C.symm ((volume : Measure E₀).restrict C.target) :=
    C.continuousOn_symm.aemeasurable C.open_target.measurableSet
  rw [hIm]
  change μ R = volume U
  rw [hμR, ch30AtlasVolume_restrict_source_eq_ambient_map hD hF c,
    Measure.map_apply_of_aemeasurable han hR,
    Measure.restrict_apply' C.open_target.measurableSet, hPre]
  exact (ch30RealCoordinateEquiv_measurePreserving n).measure_preimage hU.nullMeasurableSet

/-- Actual atlas volume, bundled as the original Cannas LiouvilleMeasure
on the exact real coordinate model. -/
def ch30RealVertexLiouvilleMeasure
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    letI := ch30RealVertexIsManifold hD hF
    LiouvilleMeasure (ch30RealVertexSymplecticForm hD hF) := by
  letI := ch30RealVertexChartedSpace hD hF
  letI := ch30RealVertexIsManifold hD hF
  refine ⟨ch30AtlasVolume hD hF, ?_⟩
  intro p U hU hUT
  have h := chart_mem_atlas R₀ p
  obtain ⟨c,hc⟩ := h
  have hUT' : U ⊆ (ch30RealVertexChart c).target := hc.symm ▸ hUT
  have hd : ∀ y ∈ U,
      Form.inChart (ch30RealVertexSymplecticForm hD hF).form p y = ch30RealStandardTensor n := by
    intro y hy
    change Form.pullback (E := R₀) (F := R₀) (chartAt R₀ p).symm
      (ch30RealGlobalForm hD hF) y = ch30RealStandardTensor n
    rw [← hc]
    exact ch30RealGlobalForm_inAtlas hD hF c y (hUT' hy)
  rw [ch30_liouvilleDensity_lintegral_eq_volume_of_standard_chart
    (ch30RealVertexSymplecticForm hD hF) p U hU hd, ← hc]
  exact ch30AtlasVolume_realChart_image hD hF c U hU hUT'

theorem ch30RealVertexLiouvilleMeasure_measure
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    letI := ch30RealVertexIsManifold hD hF
    (ch30RealVertexLiouvilleMeasure hD hF).measure = ch30AtlasVolume hD hF := rfl

#print axioms ch30AtlasVolume_realChart_image
#print axioms ch30RealVertexLiouvilleMeasure
#print axioms ch30RealVertexLiouvilleMeasure_measure

end CannasHarness.Delzant

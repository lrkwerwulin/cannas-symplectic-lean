import CannasHarness.CodexAIGCChapter30NativeStokesCompact

/-! Actual signed change of variables from a chosen old atlas chart
to a separate smooth open partial chart, without changing chartAt. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6800000

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeOrientedIntegration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {k : ℕ}

/-- The actual pullback along a distinct open partial chart's inverse. -/
def partialChartForm (d : OpenPartialHomeomorph M E) (A : Form E M k) :
    Form E E k := Form.pullback (E := E) d.symm A

def partialChartTopCoefficient (b : Basis (Fin k) ℝ E) (d : OpenPartialHomeomorph M E)
    (A : Form E M k) (z : E) : ℝ := partialChartForm d A z b

def oldToPartialChart (q : M) (d : OpenPartialHomeomorph M E) : OpenPartialHomeomorph E E :=
  (chartAt E q).symm.trans d

omit [NormedSpace ℝ E] in
theorem oldToPartialChart_source (q : M) (d : OpenPartialHomeomorph M E) :
    (oldToPartialChart q d).source =
      (chartAt E q).target ∩ (chartAt E q).symm ⁻¹' d.source :=
  OpenPartialHomeomorph.trans_source _ _

omit [NormedSpace ℝ E] in
theorem oldToPartialChart_image (q : M) (d : OpenPartialHomeomorph M E) {R : Set M}
    (hq : R ⊆ (chartAt E q).source) :
    oldToPartialChart q d '' (chartAt E q '' R) = d '' R := by
  rw [image_image]
  apply Set.EqOn.image_eq
  intro x hx
  change d ((chartAt E q).symm (chartAt E q x)) = d x
  rw [(chartAt E q).left_inv (hq hx)]

omit [NormedSpace ℝ E] in
theorem oldToPartialChart_image_subset (q : M) (d : OpenPartialHomeomorph M E) {R : Set M}
    (hq : R ⊆ (chartAt E q).source) (hd : R ⊆ d.source) :
    chartAt E q '' R ⊆ (oldToPartialChart q d).source := by
  rintro _ ⟨x,hx,rfl⟩
  rw [oldToPartialChart_source]
  refine ⟨(chartAt E q).map_source (hq hx),?_⟩
  change (chartAt E q).symm (chartAt E q x) ∈ d.source
  rw [(chartAt E q).left_inv (hq hx)]
  exact hd hx

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem oldToPartialChart_hasFDeriv (q : M) (d : OpenPartialHomeomorph M E)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source)
    {y : E} (hy : y ∈ (oldToPartialChart q d).source) :
    HasFDerivAt (oldToPartialChart q d) (fderiv ℝ (oldToPartialChart q d) y) y := by
  rw [oldToPartialChart_source] at hy
  have hq : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E q).symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) hy.1
  have hd' := (hd _ hy.2).contMDiffAt (d.open_source.mem_nhds hy.2)
  exact ((hd'.comp y hq).contDiffAt.differentiableAt (by simp)).hasFDerivAt

/-- Actual chart-tensor change of variables. It is derived using the
true derivative of the inverse and chain rule on actual chart domains. -/
theorem partialChartForm_overlap (A : Form E M k) (q : M) (d : OpenPartialHomeomorph M E)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target)
    {y : E} (hy : y ∈ (oldToPartialChart q d).source) :
    Form.inChart A q y =
      (partialChartForm d A (oldToPartialChart q d y)).compContinuousLinearMap
        (fderiv ℝ (oldToPartialChart q d) y) := by
  let J := 𝓘(ℝ,E)
  let e := chartAt E q
  let x := e.symm y
  let S := oldToPartialChart q d
  have hy' : y ∈ e.target ∧ x ∈ d.source := by
    rwa [oldToPartialChart_source] at hy
  have he : MDifferentiableAt J J e.symm y :=
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := J) (n := ∞) q) hy'.1).mdifferentiableAt (by simp)
  have hm : d.MDifferentiable J J :=
    ⟨fun z hz => (hd z hz).mdifferentiableWithinAt (by simp),
      fun z hz => (hi z hz).mdifferentiableWithinAt (by simp)⟩
  have hS : fderiv ℝ S y =
      (show E →L[ℝ] E from mfderiv J J d x).comp (mfderiv J J e.symm y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y (hm.mdifferentiableAt hy'.2) he
  have hDx := hm.symm_comp_deriv hy'.2
  have hp : d.symm (S y) = x := d.left_inv hy'.2
  unfold Form.inChart partialChartForm Form.pullback
  change (show NativeAlt E k from A x).compContinuousLinearMap (mfderiv J J e.symm y) =
    ((show NativeAlt E k from A (d.symm (S y))).compContinuousLinearMap
        (mfderiv J J d.symm (S y))).compContinuousLinearMap (fderiv ℝ S y)
  rw [hp]
  apply ContinuousAlternatingMap.ext
  intro v
  change A x (fun i => (mfderiv J J e.symm y) (v i)) =
    A x (fun i => (mfderiv J J d.symm (d x))
      ((fderiv ℝ S y) (v i)))
  congr 1
  apply funext
  intro j
  have ht := DFunLike.congr_fun hS (v j)
  change (fderiv ℝ S y) (v j) = (mfderiv J J d x) ((mfderiv J J e.symm y) (v j)) at ht
  rw [ht]
  exact (DFunLike.congr_fun hDx ((mfderiv J J e.symm y) (v j))).symm

theorem partialChartTopCoefficient_overlap_abs (b : Basis (Fin k) ℝ E) (A : Form E M k)
    (q : M) (d : OpenPartialHomeomorph M E)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target)
    {y : E} (hy : y ∈ (oldToPartialChart q d).source)
    (hp : 0 < (fderiv ℝ (oldToPartialChart q d) y).det) :
    |(fderiv ℝ (oldToPartialChart q d) y).det| •
      partialChartTopCoefficient b d A (oldToPartialChart q d y) = topFormCoefficient b A q y := by
  rw [abs_of_pos hp,smul_eq_mul,topFormCoefficient,partialChartForm_overlap A q d hd hi hy]
  exact (topCAM_pullback_basis b _ _).symm

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Actual set-integral transfer to a distinct smooth chart with
positive differential, with the very same Haar normalization. -/
theorem partialChartIntegral_sameRegion (b : Basis (Fin k) ℝ E) (A : Form E M k)
    (q : M) (d : OpenPartialHomeomorph M E)
    (hd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d d.source)
    (hi : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ d.symm d.target)
    (R : Set M) (hq : R ⊆ (chartAt E q).source) (hc : R ⊆ d.source)
    (hr : MeasurableSet (chartAt E q '' R))
    (hp : ∀ y ∈ (chartAt E q '' R), 0 < (fderiv ℝ (oldToPartialChart q d) y).det) :
    (∫ z in d '' R, partialChartTopCoefficient b d A z ∂μ) =
      topFormChartIntegral μ b A q (chartAt E q '' R) := by
  have hsub := oldToPartialChart_image_subset q d hq hc
  rw [← oldToPartialChart_image q d hq]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hr
    (fun y hy => (oldToPartialChart_hasFDeriv q d hd (hsub hy)).hasFDerivWithinAt)
    ((oldToPartialChart q d).injOn.mono hsub)]
  exact setIntegral_congr_fun hr (fun y hy =>
    partialChartTopCoefficient_overlap_abs b A q d hd hi (hsub hy) (hp y hy))

end CannasHarness.Smooth.NativeOrientedIntegration

import CannasHarness.CodexAIGCChapter26HaarForms
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! §26.2 PDF173:b007 prerequisite: compact-parameter Bochner differentiation
and the native Haar exterior derivative comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open MeasureTheory Set Filter TopologicalSpace
namespace CannasHarness.Smooth.Ch26InvariantExtension

section Kernel
variable {T E B : Type*} [TopologicalSpace T] [CompactSpace T]
  [MeasurableSpace T] [BorelSpace T] {μ : Measure T} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ B] in
private theorem compactKernel_parameter_continuous {F : T × E → B} {s : Set E}
    (hF : ContinuousOn F (univ ×ˢ s)) {x : E} (hx : x ∈ s) :
    Continuous (fun t : T => F (t,x)) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ⟨mem_univ _,hx⟩)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ B] in
private theorem compactKernel_integrable (f : T → B) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem compactKernel_hasFDerivAt {s : Set E} (hs : IsOpen s)
    (F : T × E → B) (F' : T × E → E →L[ℝ] B)
    (hF : ContinuousOn F (univ ×ˢ s)) (hF' : ContinuousOn F' (univ ×ˢ s))
    (hd : ∀ (t : T) (y : E), y ∈ s → HasFDerivAt (fun z => F (t,z)) (F' (t,y)) y)
    {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun y => ∫ t, F (t,y) ∂μ) (∫ t, F' (t,x) ∂μ) x := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hs x hx
  let q := Metric.ball x (r/2)
  let K := (univ : Set T) ×ˢ Metric.closedBall x (r/2)
  have hq : q ∈ 𝓝 x := Metric.ball_mem_nhds _ (by positivity)
  have hqS : q ⊆ s := fun y hy => hrS (Metric.mem_ball.mpr
    (lt_trans (Metric.mem_ball.mp hy) (by linarith)))
  have hks : K ⊆ (univ : Set T) ×ˢ s := by
    rintro ⟨t,y⟩ ⟨_,hy⟩
    exact ⟨mem_univ _,hrS (Metric.mem_ball.mpr (lt_of_le_of_lt hy (by linarith)))⟩
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall x (r/2))).exists_bound_of_continuousOn
    (hF'.mono hks)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := q)
    (F' := fun y t => F' (t,y)) (bound := fun _ => C) hq
  · filter_upwards [hq] with y hy
    exact ((compactKernel_parameter_continuous hF (hqS hy)).integrable_of_hasCompactSupport (μ := μ)
      (isClosed_tsupport _).isCompact).aestronglyMeasurable
  · exact (compactKernel_parameter_continuous hF hx).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  · exact ((compactKernel_parameter_continuous hF' hx).integrable_of_hasCompactSupport (μ := μ)
      (isClosed_tsupport _).isCompact).aestronglyMeasurable
  · exact Eventually.of_forall fun t y hy => hC (t,y) ⟨mem_univ _,Metric.ball_subset_closedBall hy⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun t y hy => hd t y (hqS hy)
end Kernel

#print axioms compactKernel_hasFDerivAt

section Native
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IX" => 𝓘(ℝ,D × D)

def haarChartCoeff {k : ℕ} (α : Form D G k) (p : G) (gy : G × D) :
    D [⋀^Fin k]→L[ℝ] ℝ :=
  nativeEuclideanPullback (fun y : D => gy.1⁻¹ * (chartAt D p).symm y) α gy.2

set_option backward.isDefEq.respectTransparency false in
theorem haarChartCoeff_eq_inChart {k : ℕ} (α : Form D G k) (p g : G) {y : D}
    (hy : y ∈ (chartAt D p).target) :
    haarChartCoeff α p (g,y) = Form.inChart (Form.pullback (E := D) (fun q => g⁻¹*q) α) p y := by
  let e := chartAt D p
  let S : D →L[ℝ] D := mfderiv ID ID e.symm y
  let L : G → G := fun q => g⁻¹*q
  have hL : ContMDiff ID ID ∞ L := contMDiff_const.mul contMDiff_id
  have hs : ContMDiffAt ID ID ∞ e.symm y :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy
  have h := mfderiv_comp y (hL.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  change (mfderiv ID ID (L ∘ e.symm) y : D →L[ℝ] D) =
    (mfderiv ID ID L (e.symm y)).comp S at h
  apply ContinuousAlternatingMap.ext
  intro v
  change α (L (e.symm y)) (fun i => mfderiv ID ID (L ∘ e.symm) y (v i)) =
    α (L (e.symm y)) (fun i => mfderiv ID ID L (e.symm y) (S (v i)))
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- In local charts of the group parameter, the actual integrand is jointly
smooth in parameter and spatial coordinates. -/
theorem haarChartCoeff_joint_chart_smoothOn {k : ℕ} (α : Form D G k)
    (hα : α.IsSmooth) (p g : G) :
    ContDiffOn ℝ ∞ (fun z : D × D => haarChartCoeff α p ((chartAt D g).symm z.1,z.2))
      ((chartAt D g).target ×ˢ (chartAt D p).target) := by
  let c := chartAt D g
  let e := chartAt D p
  let f (z : D × D) : G := (c.symm z.1)⁻¹ * e.symm z.2
  let s := c.target ×ˢ e.target
  have hs : IsOpen s := c.open_target.prod e.open_target
  have hf (z : D × D) (hz : z ∈ s) : ContMDiffAt IX ID ∞ f z := by
    have h₁ : ContMDiffAt IX ID ∞ (fun z : D × D => c.symm z.1) z :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas g) hz.1).comp z
        (ContinuousLinearMap.fst ℝ D D).contDiff.contDiffAt.contMDiffAt
    have h₂ : ContMDiffAt IX ID ∞ (fun z : D × D => e.symm z.2) z :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.2).comp z
        (ContinuousLinearMap.snd ℝ D D).contDiff.contDiffAt.contMDiffAt
    exact h₁.inv.mul h₂
  let J := ContinuousLinearMap.inr ℝ D D
  let C : ((D × D) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM J
  have hloc : ContDiffOn ℝ ∞ (nativeEuclideanPullback f α) s := by
    intro z hz
    exact (euclideanPullback_contDiffAt α hα (hf z hz)
      ((show ∀ᶠ w in 𝓝 z, w ∈ s from hs.mem_nhds hz).mono hf)).contDiffWithinAt
  apply (C.contDiff.comp_contDiffOn hloc).congr
  rintro ⟨x,y⟩ hz
  let j : D → D × D := fun q => (x,q)
  have hj : HasFDerivAt j J y := (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hd := mfderiv_comp y ((hf (x,y) hz).mdifferentiableAt (by simp)) hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hj.fderiv] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  change α (f (x,y)) (fun i => mfderiv ID ID (f ∘ j) y (v i)) =
    α (f (x,y)) (fun i => mfderiv IX ID f (x,y) (J (v i)))
  exact congrArg (α (f (x,y))) (funext fun i => DFunLike.congr_fun hd (v i))

def haarChartCoeffDerivative {k : ℕ} (α : Form D G k) (p : G) (gy : G × D) :
    D →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
  fderiv ℝ (fun y => haarChartCoeff α p (gy.1,y)) gy.2

private theorem haarChartCoeff_regular {k : ℕ} (α : Form D G k)
    (hα : α.IsSmooth) (p : G) :
    ContinuousOn (haarChartCoeff α p) (univ ×ˢ (chartAt D p).target) ∧
    ContinuousOn (haarChartCoeffDerivative α p) (univ ×ˢ (chartAt D p).target) ∧
    ∀ (g : G) (y : D), y ∈ (chartAt D p).target →
      HasFDerivAt (fun z => haarChartCoeff α p (g,z)) (haarChartCoeffDerivative α p (g,y)) y := by
  let e := chartAt D p
  have H (g : G) (y : D) (hy : y ∈ e.target) :
      ContinuousAt (haarChartCoeff α p) (g,y) ∧
      ContinuousAt (haarChartCoeffDerivative α p) (g,y) ∧
      HasFDerivAt (fun z => haarChartCoeff α p (g,z)) (haarChartCoeffDerivative α p (g,y)) y := by
    let c := chartAt D g
    let s := c.target ×ˢ e.target
    let K (z : D × D) := haarChartCoeff α p (c.symm z.1,z.2)
    let V (z : G × D) := (c z.1,z.2)
    let J := ContinuousLinearMap.inr ℝ D D
    let Q (z : D × D) := (fderiv ℝ K z).comp J
    have hs : IsOpen s := c.open_target.prod e.open_target
    have hK : ContDiffOn ℝ ∞ K s := haarChartCoeff_joint_chart_smoothOn α hα p g
    have hQ : ContDiffOn ℝ ∞ Q s :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hK).2.clm_comp contDiffOn_const
    have hg : g ∈ c.source := mem_chart_source D g
    have hV : ContinuousAt V (g,y) :=
      ((c.continuousAt hg).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hz : V (g,y) ∈ s := ⟨c.map_source hg,hy⟩
    have hnear : ∀ᶠ z : G × D in 𝓝 (g,y), z.1 ∈ c.source ∧ z.2 ∈ e.target :=
      (c.open_source.prod e.open_target).mem_nhds (show (g,y) ∈ c.source ×ˢ e.target from ⟨hg,hy⟩)
    have hD (q : G) (w : D) (hq : q ∈ c.source) (hw : w ∈ e.target) :
        HasFDerivAt (fun z => haarChartCoeff α p (q,z)) (Q (c q,w)) w := by
      let j : D → D × D := fun z => (c q,z)
      have hj : HasFDerivAt j J w := (hasFDerivAt_const (c q) w).prodMk (hasFDerivAt_id w)
      have hqp : (c q,w) ∈ s := ⟨c.map_source hq,hw⟩
      have hk := ((hK (c q,w) hqp).contDiffAt (hs.mem_nhds hqp)).differentiableAt (by simp)
      have hh := hk.hasFDerivAt.comp w hj
      have heq : K ∘ j = fun z => haarChartCoeff α p (q,z) := by
        funext z
        change haarChartCoeff α p (c.symm (c q),z) = _
        rw [c.left_inv hq]
      rwa [heq] at hh
    refine ⟨?_,?_,?_⟩
    · have hC : ContinuousAt (K ∘ V) (g,y) :=
        ((hK _ hz).contDiffAt (hs.mem_nhds hz)).continuousAt.comp hV
      apply hC.congr
      filter_upwards [hnear] with z hz
      change haarChartCoeff α p (c.symm (c z.1),z.2) = _
      rw [c.left_inv hz.1]
    · have hC : ContinuousAt (Q ∘ V) (g,y) :=
        ((hQ _ hz).contDiffAt (hs.mem_nhds hz)).continuousAt.comp hV
      apply hC.congr
      filter_upwards [hnear] with z hz
      exact (hD z.1 z.2 hz.1 hz.2).fderiv.symm
    · have hd := hD g y hg hy
      change HasFDerivAt _ (fderiv ℝ (fun z => haarChartCoeff α p (g,z)) y) y
      rw [hd.fderiv]
      exact hd
  exact ⟨fun z hz => (H z.1 z.2 hz.2).1.continuousWithinAt,
    fun z hz => (H z.1 z.2 hz.2).2.1.continuousWithinAt,
    fun g y hy => (H g y hy).2.2⟩
section Haar
variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
local notation "μH" => (Ch26CEH1.whiteheadCompactHaar (G := G))

set_option backward.isDefEq.respectTransparency false in
theorem haarAverageForm_inChart {k : ℕ} (α : Form D G k) (hα : α.IsSmooth)
    (p : G) {y : D} (hy : y ∈ (chartAt D p).target) :
    Form.inChart (haarAverageForm α) p y = ∫ g, haarChartCoeff α p (g,y) ∂μH := by
  let e := chartAt D p
  let S : D →L[ℝ] D := mfderiv ID ID e.symm y
  let C : (D [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM S
  change C (∫ g, inverseTranslateCoeff α (e.symm y) g ∂μH) = _
  rw [← C.integral_comp_comm (inverseTranslateCoeff_integrable α hα (e.symm y))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  exact (haarChartCoeff_eq_inChart α p g hy).symm

variable [FiniteDimensional ℝ D]
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the genuine Haar-average coefficient is the Haar integral
of the actual spatial derivative in every native chart. -/
theorem haarAverageForm_chart_hasFDerivAt {k : ℕ} (α : Form D G k) (hα : α.IsSmooth)
    (p : G) {y : D} (hy : y ∈ (chartAt D p).target) :
    HasFDerivAt (Form.inChart (haarAverageForm α) p)
      (∫ g, haarChartCoeffDerivative α p (g,y) ∂μH) y := by
  letI : (μH).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  letI : IsFiniteMeasure μH := ⟨by rw [Ch26CEH1.whiteheadCompactHaar_univ]; simp⟩
  have h := haarChartCoeff_regular α hα p
  apply (compactKernel_hasFDerivAt (μ := μH) (chartAt D p).open_target _ _ h.1 h.2.1 h.2.2 hy).congr_of_eventuallyEq
  filter_upwards [(chartAt D p).open_target.mem_nhds hy] with z hz
  exact haarAverageForm_inChart α hα p hz

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ D] in
private theorem haarDerivative_chart_center (p : G) :
    (mfderiv ID ID (chartAt D p) p : D →L[ℝ] D) = ContinuousLinearMap.id ℝ D := by
  have he : (⇑(extChartAt ID p) : G → D) = chartAt D p := by rw [extChartAt_coe]; rfl
  rw [← he, mfderiv_extChartAt_self]
  rfl

/-- The actual normalized Haar projection commutes with the intrinsic
exterior derivative, in every degree including zero. -/
theorem haarAverageForm_exteriorDerivative {k : ℕ} (α : Form D G k) (hα : α.IsSmooth) :
    (haarAverageForm α).exteriorDerivative = haarAverageForm α.exteriorDerivative := by
  funext p
  let e := chartAt D p
  let y := e p
  let A := haarAverageForm α
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ D ℝ (n := k)
  let F := haarChartCoeffDerivative α p
  have hy : y ∈ e.target := e.map_source (mem_chart_source D p)
  have ha : A.exteriorDerivative p = L (∫ g, F (g,y) ∂μH) := by
    change (extDerivWithin (Form.inChart A p) e.target y).compContinuousLinearMap
      (mfderiv ID ID e p) = _
    rw [show (mfderiv ID ID e p : D →L[ℝ] D) = _ from haarDerivative_chart_center p]
    change L (fderivWithin ℝ (Form.inChart A p) e.target y) = _
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy),
      (haarAverageForm_chart_hasFDerivAt α hα p hy).fderiv]
  letI : (μH).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hc : Continuous (fun g : G => F (g,y)) :=
    compactKernel_parameter_continuous (F := F) (haarChartCoeff_regular α hα p).2.1 hy
  let f : G → (D →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ)) := fun g => F (g,y)
  have hcf : Continuous f := hc
  have hi := compactKernel_integrable (μ := μH) f hcf
  rw [ha]
  change L (∫ g, f g ∂μH) = ∫ g, inverseTranslateCoeff α.exteriorDerivative p g ∂μH
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := D [⋀^Fin (k+1)]→L[ℝ] ℝ) hi).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  let T : G → G := fun q => g⁻¹*q
  let B := Form.pullback (E := D) T α
  have hT : ContMDiff ID ID ∞ T := contMDiff_const.mul contMDiff_id
  have he : (fun z => haarChartCoeff α p (g,z)) =ᶠ[𝓝 y] Form.inChart B p := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact haarChartCoeff_eq_inChart α p g hz
  have hlocal : L (F (g,y)) = B.exteriorDerivative p := by
    change L (fderiv ℝ (fun z => haarChartCoeff α p (g,z)) y) =
      (extDerivWithin (Form.inChart B p) e.target y).compContinuousLinearMap (mfderiv ID ID e p)
    rw [show (mfderiv ID ID e p : D →L[ℝ] D) = _ from haarDerivative_chart_center p]
    change L (fderiv ℝ (fun z => haarChartCoeff α p (g,z)) y) =
      L (fderivWithin ℝ (Form.inChart B p) e.target y)
    rw [he.fderiv_eq, fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  exact hlocal.trans (Ch02Cotangent.exteriorDerivative_pullback_real T hT α hα p)
end Haar
end Native

#print axioms haarChartCoeff_eq_inChart
#print axioms haarChartCoeff_joint_chart_smoothOn
#print axioms haarAverageForm_chart_hasFDerivAt
#print axioms haarAverageForm_exteriorDerivative
end CannasHarness.Smooth.Ch26InvariantExtension

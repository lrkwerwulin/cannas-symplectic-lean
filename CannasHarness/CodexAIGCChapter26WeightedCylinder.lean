import CannasHarness.CodexAIGCChapter26LocalStationaryFamily

/-! §26.2 PDF173:b007 prerequisite: native parameter-dependent cylinder
kernels and genuine smooth zero extension under a supported cut-off. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch26InvariantExtension
section Group
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
local notation "ID" => 𝓘(ℝ,D)
local notation "IT" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,D))
local notation "IH" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) (ModelWithCorners.prod 𝓘(ℝ,D) 𝓘(ℝ,D)))
local notation "IX" => 𝓘(ℝ,ℝ × (D × D))
local notation "IY" => 𝓘(ℝ,ℝ × D)
local notation "IZ" => 𝓘(ℝ,D × D)

def localCylinderSlice (H : ℝ × (G × G) → G) (g : G) : ℝ × G → G :=
  fun tx => H (tx.1,(g,tx.2))

omit [Group G] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem localCylinderSlice_smooth {U : Set G} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ))) {g : G} (hg : g ∈ U) :
    ContMDiff IT ID ∞ (localCylinderSlice H g) := by
  let J : ℝ × G → ℝ × (G × G) := fun z => (z.1,(g,z.2))
  have hj : ContMDiff IT IH ∞ J :=
    contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)
  rw [← contMDiffOn_univ]
  exact hH.comp hj.contMDiffOn (fun z _ => ⟨mem_univ _,hg,mem_univ _⟩)

/-- Literal chart-valued time contraction, with the parameter fixed in the
spatial derivative. -/
def localCylinderChartKernel {k : ℕ} (H : ℝ × (G × G) → G) (α : Form D G (k+1))
    (p : G) (t : ℝ) (g : G) (y : D) : D [⋀^Fin k]→L[ℝ] ℝ :=
  cylinderVertical (chartCylinderPullback (localCylinderSlice H g) α p) t y

private def insertFixedParameter : (ℝ × D) →L[ℝ] ℝ × (D × D) :=
  (ContinuousLinearMap.fst ℝ ℝ D).prod
    ((0 : (ℝ × D) →L[ℝ] D).prod (ContinuousLinearMap.snd ℝ ℝ D))

set_option backward.isDefEq.respectTransparency false in
/-- The actual time-contraction integrand is smooth in all three Euclidean
variables on the real parameter and spatial domains. -/
theorem localCylinderChartKernel_joint_smoothOn {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth) (a p : G) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (D × D) => localCylinderChartKernel H α p
      z.1 ((chartAt D a).symm z.2.1) z.2.2)
      (univ ×ˢ (((chartAt D a).target ∩ (chartAt D a).symm ⁻¹' U) ×ˢ (chartAt D p).target)) := by
  let c := chartAt D a
  let e := chartAt D p
  let s : Set (ℝ × (D × D)) := univ ×ˢ ((c.target ∩ c.symm ⁻¹' U) ×ˢ e.target)
  have hs : IsOpen s := isOpen_univ.prod
    ((c.symm.continuousOn.isOpen_inter_preimage c.open_target hU).prod e.open_target)
  let J (z : ℝ × (D × D)) : ℝ × (G × G) := (z.1,(c.symm z.2.1,e.symm z.2.2))
  let f := H ∘ J
  have hJ (z : ℝ × (D × D)) (hz : z ∈ s) : ContMDiffAt IX IH ∞ J z := by
    have hTc : ContMDiffAt ID ID ∞ c.symm z.2.1 :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz.2.1.1
    have hTe : ContMDiffAt ID ID ∞ e.symm z.2.2 :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hz.2.2
    let P := ContinuousLinearMap.snd ℝ ℝ (D × D)
    let P₁ := (ContinuousLinearMap.fst ℝ D D).comp P
    let P₂ := (ContinuousLinearMap.snd ℝ D D).comp P
    exact (ContinuousLinearMap.fst ℝ ℝ (D × D)).contDiff.contDiffAt.contMDiffAt.prodMk
      ((hTc.comp z P₁.contDiff.contDiffAt.contMDiffAt).prodMk
        (hTe.comp z P₂.contDiff.contDiffAt.contMDiffAt))
  have hf (z : ℝ × (D × D)) (hz : z ∈ s) : ContMDiffAt IX ID ∞ f z := by
    have hj : J z ∈ univ ×ˢ (U ×ˢ (univ : Set G)) := ⟨mem_univ _,hz.2.1.2,mem_univ _⟩
    have ho : IsOpen ((univ : Set ℝ) ×ˢ (U ×ˢ (univ : Set G))) :=
      isOpen_univ.prod (hU.prod isOpen_univ)
    exact ((hH (J z) hj).contMDiffAt (ho.mem_nhds hj)).comp z (hJ z hz)
  have hB : ContDiffOn ℝ ∞ (nativeEuclideanPullback f α) s := by
    intro z hz
    exact (euclideanPullback_contDiffAt α hα (hf z hz)
      ((show ∀ᶠ w in 𝓝 z, w ∈ s from hs.mem_nhds hz).mono hf)).contDiffWithinAt
  let P : (ℝ × (D × D)) [⋀^Fin (k+1)]→L[ℝ] ℝ →L[ℝ] D [⋀^Fin k]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ D)).comp
      (((ContinuousLinearMap.apply ℝ ((ℝ × D) [⋀^Fin k]→L[ℝ] ℝ) ((1,0) : ℝ × D)).comp
        ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap).comp
          (ContinuousAlternatingMap.compContinuousLinearMapCLM (insertFixedParameter (D := D))))
  apply (P.contDiff.comp_contDiffOn hB).congr
  rintro ⟨t,x,y⟩ hz
  let j : ℝ × D → ℝ × (D × D) := fun w => (w.1,(x,w.2))
  have hj : HasFDerivAt j insertFixedParameter (t,y) :=
    ((ContinuousLinearMap.fst ℝ ℝ D).hasFDerivAt).prodMk
      ((hasFDerivAt_const x (t,y)).prodMk (ContinuousLinearMap.snd ℝ ℝ D).hasFDerivAt)
  have hd := mfderiv_comp (t,y) ((hf (t,x,y) hz).mdifferentiableAt (by simp))
    hj.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hj.fderiv] at hd
  apply ContinuousAlternatingMap.ext
  intro v
  let w := @Fin.cons k (fun _ => ℝ × D) (1,0) (fun i => (0,v i))
  let A : ℝ × D →L[ℝ] D := mfderiv IY ID (f ∘ j) (t,y)
  let B : ℝ × (D × D) →L[ℝ] D := mfderiv IX ID f (t,x,y)
  change A = B.comp insertFixedParameter at hd
  change α (f (t,x,y)) (fun i => A (w i)) =
    α (f (t,x,y)) (fun i => B (insertFixedParameter (w i)))
  exact congrArg (α (f (t,x,y))) (funext fun i => DFunLike.congr_fun hd (w i))

private theorem weightedCylinder_inverseChart_center (p : G) :
    (show D →L[ℝ] D from mfderiv ID ID (chartAt D p).symm (chartAt D p p)) =
      ContinuousLinearMap.id ℝ D := by
  let S : D →L[ℝ] D := mfderiv ID ID (chartAt D p).symm (chartAt D p p)
  let T : D →L[ℝ] D := mfderiv ID ID (chartAt D p) p
  have h := (mdifferentiable_chart (I := ID) p).symm_comp_deriv (mem_chart_source D p)
  change S.comp T = ContinuousLinearMap.id ℝ D at h
  have he : (⇑(extChartAt ID p) : G → D) = chartAt D p := by rw [extChartAt_coe]; rfl
  have hT : T = ContinuousLinearMap.id ℝ D := by
    change (mfderiv ID ID (chartAt D p) p : D →L[ℝ] D) = _
    rw [← he,mfderiv_extChartAt_self]
    rfl
  rwa [hT,ContinuousLinearMap.comp_id] at h


section Weighted
variable [FiniteDimensional ℝ D]

/-- Pointwise scalar weighting of the genuine intrinsic cylinder primitive.
Outside the support this is exactly zero, irrespective of the unused local H. -/
def weightedCylinderPrimitive {k : ℕ} (φ : G → ℝ) (H : ℝ × (G × G) → G)
    (α : Form D G (k+1)) (g : G) : Form D G k :=
  φ g • manifoldCylinderPrimitive (localCylinderSlice H g) α 0 1

set_option backward.isDefEq.respectTransparency false in
theorem weightedCylinderPrimitive_chart_joint_smoothOn {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U)
    (a p : G) :
    ContDiffOn ℝ ∞
      (fun z : D × D => Form.inChart (weightedCylinderPrimitive φ H α ((chartAt D a).symm z.1)) p z.2)
      ((chartAt D a).target ×ˢ (chartAt D p).target) := by
  let c := chartAt D a
  let e := chartAt D p
  let s := (c.target ∩ c.symm ⁻¹' U) ×ˢ e.target
  let K (z : ℝ × (D × D)) := localCylinderChartKernel H α p z.1 (c.symm z.2.1) z.2.2
  let W (z : D × D) := Form.inChart (weightedCylinderPrimitive φ H α (c.symm z.1)) p z.2
  have hs : IsOpen s := (c.symm.continuousOn.isOpen_inter_preimage c.open_target hU).prod e.open_target
  have hd := cylinderParametricIntegral_contDiffOn hs K
    (localCylinderChartKernel_joint_smoothOn hU H hH α hα a p) 0 1
  have hC (z : D × D) (hz : z.1 ∈ c.target) :
      ContMDiffAt IZ ID ∞ (fun w : D × D => c.symm w.1) z :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas a) hz).comp z
      (ContinuousLinearMap.fst ℝ D D).contDiff.contDiffAt.contMDiffAt
  intro z hz
  change ContDiffWithinAt ℝ ∞ W (c.target ×ˢ e.target) z
  apply ContDiffAt.contDiffWithinAt
  by_cases hzs : c.symm z.1 ∈ tsupport φ
  · have hsz : z ∈ s := ⟨⟨hz.1,hsp hzs⟩,hz.2⟩
    have hp : ContDiffAt ℝ ∞ (fun w : D × D => φ (c.symm w.1)) z :=
      (hφ.contMDiffAt.comp z (hC z hz.1)).contDiffAt
    apply (hp.smul ((hd z hsz).contDiffAt (hs.mem_nhds hsz))).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds hsz] with w hw
    let g := c.symm w.1
    have hh := manifoldCylinderPrimitive_inChart (localCylinderSlice H g)
      (localCylinderSlice_smooth H hH hw.1.2) α hα 0 1 p hw.2
    have he : W w = φ g • Form.inChart (manifoldCylinderPrimitive (localCylinderSlice H g) α 0 1) p w.2 := by
      ext v
      rfl
    rw [he,hh]
    rfl
  · have hn : ∀ᶠ w : D × D in 𝓝 z, c.symm w.1 ∈ (tsupport φ)ᶜ :=
      (hC z hz.1).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hzs)
    apply (contDiffAt_const (c := (0 : D [⋀^Fin k]→L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [hn] with w hw
    have hw' : φ (c.symm w.1) = 0 := by
      by_contra h
      exact hw (subset_tsupport _ h)
    change Form.inChart (φ (c.symm w.1) •
      manifoldCylinderPrimitive (localCylinderSlice H (c.symm w.1)) α 0 1) p w.2 = 0
    rw [hw',zero_smul]
    rfl

/-- Weight and then regard the actual primitive in a fixed spatial chart. -/
def weightedCylinderChartCoeff {k : ℕ} (φ : G → ℝ) (H : ℝ × (G × G) → G)
    (α : Form D G (k+1)) (p : G) (gy : G × D) : D [⋀^Fin k]→L[ℝ] ℝ :=
  Form.inChart (weightedCylinderPrimitive φ H α gy.1) p gy.2

def weightedCylinderChartDerivative {k : ℕ} (φ : G → ℝ) (H : ℝ × (G × G) → G)
    (α : Form D G (k+1)) (p : G) (gy : G × D) :
    D →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
  fderiv ℝ (fun y => weightedCylinderChartCoeff φ H α p (gy.1,y)) gy.2

theorem weightedCylinderChart_regular {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U)
    (p : G) :
    ContinuousOn (weightedCylinderChartCoeff φ H α p) (univ ×ˢ (chartAt D p).target) ∧
    ContinuousOn (weightedCylinderChartDerivative φ H α p) (univ ×ˢ (chartAt D p).target) ∧
    ∀ (g : G) (y : D), y ∈ (chartAt D p).target →
      HasFDerivAt (fun z => weightedCylinderChartCoeff φ H α p (g,z)) (weightedCylinderChartDerivative φ H α p (g,y)) y := by
  let e := chartAt D p
  have H (g : G) (y : D) (hy : y ∈ e.target) :
      ContinuousAt (weightedCylinderChartCoeff φ H α p) (g,y) ∧
      ContinuousAt (weightedCylinderChartDerivative φ H α p) (g,y) ∧
      HasFDerivAt (fun z => weightedCylinderChartCoeff φ H α p (g,z)) (weightedCylinderChartDerivative φ H α p (g,y)) y := by
    let c := chartAt D g
    let s := c.target ×ˢ e.target
    let K (z : D × D) := weightedCylinderChartCoeff φ H α p (c.symm z.1,z.2)
    let V (z : G × D) := (c z.1,z.2)
    let J := ContinuousLinearMap.inr ℝ D D
    let Q (z : D × D) := (fderiv ℝ K z).comp J
    have hs : IsOpen s := c.open_target.prod e.open_target
    have hK : ContDiffOn ℝ ∞ K s := weightedCylinderPrimitive_chart_joint_smoothOn hU H hH α hα φ hφ hsp g p
    have hQ : ContDiffOn ℝ ∞ Q s :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hK).2.clm_comp contDiffOn_const
    have hg : g ∈ c.source := mem_chart_source D g
    have hV : ContinuousAt V (g,y) :=
      ((c.continuousAt hg).comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
    have hz : V (g,y) ∈ s := ⟨c.map_source hg,hy⟩
    have hnear : ∀ᶠ z : G × D in 𝓝 (g,y), z.1 ∈ c.source ∧ z.2 ∈ e.target :=
      (c.open_source.prod e.open_target).mem_nhds (show (g,y) ∈ c.source ×ˢ e.target from ⟨hg,hy⟩)
    have hD (q : G) (w : D) (hq : q ∈ c.source) (hw : w ∈ e.target) :
        HasFDerivAt (fun z => weightedCylinderChartCoeff φ H α p (q,z)) (Q (c q,w)) w := by
      let j : D → D × D := fun z => (c q,z)
      have hj : HasFDerivAt j J w := (hasFDerivAt_const (c q) w).prodMk (hasFDerivAt_id w)
      have hqp : (c q,w) ∈ s := ⟨c.map_source hq,hw⟩
      have hk := ((hK (c q,w) hqp).contDiffAt (hs.mem_nhds hqp)).differentiableAt (by simp)
      have hh := hk.hasFDerivAt.comp w hj
      have heq : K ∘ j = fun z => weightedCylinderChartCoeff φ H α p (q,z) := by
        funext z
        change weightedCylinderChartCoeff φ H α p (c.symm (c q),z) = _
        rw [c.left_inv hq]
      rwa [heq] at hh
    refine ⟨?_,?_,?_⟩
    · have hC : ContinuousAt (K ∘ V) (g,y) :=
        ((hK _ hz).contDiffAt (hs.mem_nhds hz)).continuousAt.comp hV
      apply hC.congr
      filter_upwards [hnear] with z hz
      change weightedCylinderChartCoeff φ H α p (c.symm (c z.1),z.2) = _
      rw [c.left_inv hz.1]
    · have hC : ContinuousAt (Q ∘ V) (g,y) :=
        ((hQ _ hz).contDiffAt (hs.mem_nhds hz)).continuousAt.comp hV
      apply hC.congr
      filter_upwards [hnear] with z hz
      exact (hD z.1 z.2 hz.1 hz.2).fderiv.symm
    · have hd := hD g y hg hy
      change HasFDerivAt _ (fderiv ℝ (fun z => weightedCylinderChartCoeff φ H α p (g,z)) y) y
      rw [hd.fderiv]
      exact hd
  exact ⟨fun z hz => (H z.1 z.2 hz.2).1.continuousWithinAt,
    fun z hz => (H z.1 z.2 hz.2).2.1.continuousWithinAt,
    fun g y hy => (H g y hy).2.2⟩

section Haar
variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
local notation "μH" => (Ch26CEH1.whiteheadCompactHaar (G := G))

/-- Actual normalized Haar integral of a single weighted local cylinder primitive. -/
def averageWeightedCylinderPrimitive {k : ℕ} (φ : G → ℝ) (H : ℝ × (G × G) → G)
    (α : Form D G (k+1)) : Form D G k :=
  fun p => let b : D [⋀^Fin k]→L[ℝ] ℝ :=
      ∫ g, (weightedCylinderPrimitive φ H α g p : D [⋀^Fin k]→L[ℝ] ℝ) ∂μH
    b

omit [NormedSpace ℝ D] [Group G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [FiniteDimensional ℝ D] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private theorem weightedCylinder_parameter_continuous
    {B : Type*} [TopologicalSpace B] {F : G × D → B} {s : Set D}
    (hF : ContinuousOn F (univ ×ˢ s)) {y : D} (hy : y ∈ s) :
    Continuous (fun g : G => F (g,y)) := by
  rw [← continuousOn_univ]
  exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ _ => ⟨mem_univ _,hy⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Change charts under the genuine Haar integral of the weighted kernels. -/
theorem averageWeightedCylinderPrimitive_inChart {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U)
    (p : G) {y : D} (_hy : y ∈ (chartAt D p).target) :
    Form.inChart (averageWeightedCylinderPrimitive φ H α) p y =
      ∫ g, weightedCylinderChartCoeff φ H α p (g,y) ∂μH := by
  let q := (chartAt D p).symm y
  let S : D →L[ℝ] D := mfderiv ID ID (chartAt D p).symm y
  let C : (D [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM S
  let f (g : G) : D [⋀^Fin k]→L[ℝ] ℝ := weightedCylinderPrimitive φ H α g q
  let u := (chartAt D q) q
  have hu : u ∈ (chartAt D q).target := (chartAt D q).map_source (mem_chart_source D q)
  have hc : Continuous (fun g : G => weightedCylinderChartCoeff φ H α q (g,u)) :=
    weightedCylinder_parameter_continuous (F := weightedCylinderChartCoeff φ H α q)
      (weightedCylinderChart_regular hU H hH α hα φ hφ hsp q).1 hu
  have he : (fun g : G => weightedCylinderChartCoeff φ H α q (g,u)) = f := by
    funext g
    let P : D →L[ℝ] D := mfderiv ID ID (chartAt D q).symm u
    change (weightedCylinderPrimitive φ H α g ((chartAt D q).symm u)).compContinuousLinearMap P = f g
    rw [(chartAt D q).left_inv (mem_chart_source D q),
      show P = _ from weightedCylinder_inverseChart_center q]
    rfl
  rw [he] at hc
  letI : (μH).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hi : Integrable f μH := hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  change C (∫ g, f g ∂μH) = _
  exact (C.integral_comp_comm hi).symm

/-- Spatial differentiation under the actual Haar integral of the weighted
zero-extended primitive. No domination/regularity assumption on the integral. -/
theorem averageWeightedCylinderPrimitive_chart_hasFDerivAt {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U)
    (p : G) {y : D} (hy : y ∈ (chartAt D p).target) :
    HasFDerivAt (Form.inChart (averageWeightedCylinderPrimitive φ H α) p)
      (∫ g, weightedCylinderChartDerivative φ H α p (g,y) ∂μH) y := by
  letI : IsFiniteMeasure μH := ⟨by rw [Ch26CEH1.whiteheadCompactHaar_univ]; simp⟩
  have h := weightedCylinderChart_regular hU H hH α hα φ hφ hsp p
  apply (compactKernel_hasFDerivAt (μ := μH) (chartAt D p).open_target _ _ h.1 h.2.1 h.2.2 hy).congr_of_eventuallyEq
  filter_upwards [(chartAt D p).open_target.mem_nhds hy] with z hz
  exact averageWeightedCylinderPrimitive_inChart hU H hH α hα φ hφ hsp p hz


private theorem weightedKernel_integrable {B T : Type*} [NormedAddCommGroup B]
    [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    {μ : Measure T} [IsFiniteMeasure μ] (f : T → B) (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ D] in
private theorem weightedCylinder_chart_center (p : G) :
    (mfderiv ID ID (chartAt D p) p : D →L[ℝ] D) = ContinuousLinearMap.id ℝ D := by
  have he : (⇑(extChartAt ID p) : G → D) = chartAt D p := by rw [extChartAt_coe]; rfl
  rw [← he, mfderiv_extChartAt_self]
  rfl

/-- Intrinsic exterior differentiation commutes with this actual Haar integral
of a supported cylinder primitive, in all degrees of the primitive. -/
theorem averageWeightedCylinderPrimitive_exteriorDerivative {U : Set G} (hU : IsOpen U)
    {k : ℕ} (H : ℝ × (G × G) → G)
    (hH : ContMDiffOn IH ID ∞ H (univ ×ˢ (U ×ˢ univ)))
    (α : Form D G (k+1)) (hα : α.IsSmooth)
    (φ : G → ℝ) (hφ : ContMDiff ID 𝓘(ℝ,ℝ) ∞ φ) (hsp : tsupport φ ⊆ U) (p : G) :
    (averageWeightedCylinderPrimitive φ H α).exteriorDerivative p =
      let B : G → D [⋀^Fin (k+1)]→L[ℝ] ℝ := fun g =>
        (weightedCylinderPrimitive φ H α g).exteriorDerivative p
      ∫ g, B g ∂μH := by
  let e := chartAt D p
  let y := e p
  let A := averageWeightedCylinderPrimitive φ H α
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ D ℝ (n := k)
  let F := weightedCylinderChartDerivative φ H α p
  have hy : y ∈ e.target := e.map_source (mem_chart_source D p)
  have ha : A.exteriorDerivative p = L (∫ g, F (g,y) ∂μH) := by
    change (extDerivWithin (Form.inChart A p) e.target y).compContinuousLinearMap
      (mfderiv ID ID e p) = _
    rw [show (mfderiv ID ID e p : D →L[ℝ] D) = _ from weightedCylinder_chart_center p]
    change L (fderivWithin ℝ (Form.inChart A p) e.target y) = _
    rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy),
      (averageWeightedCylinderPrimitive_chart_hasFDerivAt hU H hH α hα φ hφ hsp p hy).fderiv]
  letI : IsFiniteMeasure μH := ⟨by rw [Ch26CEH1.whiteheadCompactHaar_univ]; simp⟩
  let f : G → (D →L[ℝ] (D [⋀^Fin k]→L[ℝ] ℝ)) := fun g => F (g,y)
  have hc : Continuous f :=
    weightedCylinder_parameter_continuous (F := F)
      (weightedCylinderChart_regular hU H hH α hα φ hφ hsp p).2.1 hy
  have hi := weightedKernel_integrable (μ := μH) f hc
  rw [ha]
  change L (∫ g, f g ∂μH) = _
  refine (L.integral_comp_comm (𝕜 := ℝ) (Fₗ := D [⋀^Fin (k+1)]→L[ℝ] ℝ) hi).symm.trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  let B := weightedCylinderPrimitive φ H α g
  change L (fderiv ℝ (Form.inChart B p) y) =
    (extDerivWithin (Form.inChart B p) e.target y).compContinuousLinearMap (mfderiv ID ID e p)
  rw [show (mfderiv ID ID e p : D →L[ℝ] D) = _ from weightedCylinder_chart_center p]
  change L (fderiv ℝ (Form.inChart B p) y) = L (fderivWithin ℝ (Form.inChart B p) e.target y)
  rw [fderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
end Haar
end Weighted
end Group

#print axioms localCylinderSlice_smooth
#print axioms localCylinderChartKernel_joint_smoothOn
#print axioms weightedCylinderPrimitive_chart_joint_smoothOn
#print axioms weightedCylinderChart_regular
#print axioms averageWeightedCylinderPrimitive_inChart
#print axioms averageWeightedCylinderPrimitive_chart_hasFDerivAt
#print axioms averageWeightedCylinderPrimitive_exteriorDerivative
end CannasHarness.Smooth.Ch26InvariantExtension

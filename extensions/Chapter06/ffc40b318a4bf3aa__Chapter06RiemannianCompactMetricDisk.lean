import CannasHarness.Chapter06RiemannianNativeExpPatch
import CannasHarness.Chapter06RiemannianLocalUniformGram

/-! A single disk of the original Riemannian norm fits inside each
open neighborhood of the compact tangent zero section. No bundle
metric varying continuously by assumption is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
local notation "TM" => TangentBundle IE M

omit [T2Space M] in
def originalTangentSquare (G : SmoothRiemannianMetric E M) (z : TM) : ℝ :=
  (G.metric z.proj).bilinear z.snd z.snd

omit [T2Space M] in
theorem originalTangentSquare_in_chart (G : SmoothRiemannianMetric E M) (p : M) (z : TM)
    (h : z.proj ∈ (extChartAt IE p).source) :
    originalTangentSquare G z =
      chartGram G p (nativePhaseChart (E := E) p z).1
        (nativePhaseChart (E := E) p z).2 (nativePhaseChart (E := E) p z).2 := by
  let e := trivializationAt E (TangentSpace IE) p
  have he : z.proj ∈ e.baseSet := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,extChartAt_source] using h
  have hv : chartFrame p (e z).2 z.proj = z.snd := by
    change e.symmL ℝ z.proj (e z).2 = z.snd
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ he,e.symmL_continuousLinearMapAt he]
  rw [nativePhaseChart_apply p z h,chartGram_apply]
  dsimp only
  rw [(extChartAt IE p).left_inv h]
  change (G.metric z.proj).bilinear z.snd z.snd =
    (G.metric z.proj).bilinear (chartFrame p (e z).2 z.proj) (chartFrame p (e z).2 z.proj)
  rw [hv]

/-- The squared norm of the supplied original metric is genuinely
continuous on the whole ambient tangent bundle. -/
theorem originalTangentSquare_continuous (G : SmoothRiemannianMetric E M) :
    Continuous (originalTangentSquare G) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let p := z.proj
  let e := nativePhaseChart (E := E) p
  let c := extChartAt IE p
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hz : z ∈ e.source := (nativePhaseChart_source p z).2 hp
  have heo : IsOpen e.source := isOpen_extChartAt_source (I := IT) (tangentZero p)
  have he : ContinuousAt e z :=
    (nativePhaseChart_smooth (E := E) p).continuousOn.continuousAt (heo.mem_nhds hz)
  have hey : (e z).1 = c p := congrArg Prod.fst (nativePhaseChart_apply p z hp)
  have htarget : (e z).1 ∈ c.target := hey.symm ▸ c.map_source hp
  have hG := (chartGram_smooth G p).continuousOn.continuousAt
    ((isOpen_extChartAt_target p).mem_nhds htarget)
  have h1 := he.fst
  have h2 := he.snd
  have hEq : originalTangentSquare G =ᶠ[𝓝 z] (fun w : TM => chartGram G p (e w).1 (e w).2 (e w).2) := by
    filter_upwards [heo.mem_nhds hz] with w hw
    exact originalTangentSquare_in_chart G p w ((nativePhaseChart_source p w).1 hw)
  exact (((hG.comp (f := fun w : TM => (e w).1) h1).clm_apply h2).clm_apply h2).congr_of_eventuallyEq hEq

/-- A metric disk of one radius and all bases in a neighborhood of
one point fits in the tangent open set at the distinguished zero. -/
theorem original_metricDisk_near_base (G : SmoothRiemannianMetric E M)
    {D : Set TM} (hD : IsOpen D) {p : M} (hp : tangentZero p ∈ D) :
    ∃ (V : Set M) (a : ℝ), IsOpen V ∧ p ∈ V ∧ 0 < a ∧
      ∀ z : TM, z.proj ∈ V → originalTangentSquare G z < a → z ∈ D := by
  let C := nativePhaseChart (E := E) p
  let c := extChartAt IE p
  let x := c p
  have hp' : p ∈ c.source := mem_extChartAt_source p
  have h0 : tangentZero p ∈ C.source := (nativePhaseChart_source p (tangentZero p)).2 hp'
  have hC0 : C (tangentZero p) = (x,0) := nativePhaseChart_zero p p hp'
  let W := C.target ∩ C.symm ⁻¹' D
  have hWo : IsOpen W := (continuousOn_extChartAt_symm (I := IT) (tangentZero p)).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := IT) (tangentZero p)) hD
  have hx0 : (x,0) ∈ W := by
    rw [←hC0]
    exact ⟨C.map_source h0, by change C.symm (C (tangentZero p)) ∈ D; rw [C.left_inv h0]; exact hp⟩
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hWo.mem_nhds hx0)
  obtain ⟨U,a,hU,hx,hUt,ha,hLower⟩ := exists_positive_gram_uniform_lower (chartGram G p)
    (isOpen_extChartAt_target p) (chartGram_smooth G p).continuousOn (c.map_source hp')
    (fun v hv => chartGram_positive G p (c.map_source hp') v hv)
  let V := c.source ∩ c ⁻¹' (U ∩ Metric.ball x r)
  have hVo : IsOpen V := (continuousOn_extChartAt (I := IE) p).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := IE) p) (hU.inter Metric.isOpen_ball)
  refine ⟨V,a*r^2,hVo,⟨hp',hx,Metric.mem_ball_self hr⟩,mul_pos ha (sq_pos_of_pos hr),?_⟩
  intro z hz hen
  have hz' : z ∈ C.source := (nativePhaseChart_source p z).2 hz.1
  have hc : (C z).1 = c z.proj := congrArg Prod.fst (nativePhaseChart_apply p z hz.1)
  have hL := hLower (c z.proj) hz.2.1 (C z).2
  have hS : originalTangentSquare G z = chartGram G p (c z.proj) (C z).2 (C z).2 := by
    rw [originalTangentSquare_in_chart G p z hz.1,hc]
  have hs : ‖(C z).2‖ < r := by
    by_contra! hnr
    have hsq := (sq_le_sq₀ hr.le (norm_nonneg (C z).2)).2 hnr
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hsq ha.le).trans (hS.symm ▸ hL))) hen
  have hzC : C z ∈ Metric.ball (x,0) r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hc.symm ▸ hz.2.2,by simpa only [dist_zero_right] using hs⟩
  have hw := (hR hzC).2
  change C.symm (C z) ∈ D at hw
  rwa [C.left_inv hz'] at hw

/-- Uniform compact tangent disk lemma, with the same original
metric at all bases, including the empty compact set. -/
theorem original_metricDisk_near_compact (G : SmoothRiemannianMetric E M)
    {K : Set M} (hK : IsCompact K) {D : Set TM} (hD : IsOpen D)
    (hK0 : MapsTo tangentZero K D) :
    ∃ a > 0, ∀ z : TM, z.proj ∈ K → originalTangentSquare G z < a → z ∈ D := by
  classical
  by_cases hN : K.Nonempty
  · have hL (p : K) := original_metricDisk_near_base G hD (hK0 p.prop)
    choose V a hVo hp ha hVa using hL
    have hCover : K ⊆ ⋃ p : K, V p := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩
    obtain ⟨J,hJ⟩ := hK.elim_finite_subcover V hVo hCover
    have hJn : J.Nonempty := by
      obtain ⟨x,hx⟩ := hN
      obtain ⟨p,hp⟩ := mem_iUnion.mp (hJ hx)
      exact ⟨p,(mem_iUnion.mp hp).1⟩
    obtain ⟨p,hpJ,hm⟩ := J.exists_min_image a hJn
    refine ⟨a p,ha p,?_⟩
    intro z hz hza
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hJ hz)
    obtain ⟨hqJ,hq'⟩ := mem_iUnion.mp hq
    exact hVa q z hq' (hza.trans_le (hm q hqJ))
  · exact ⟨1,zero_lt_one,fun z hz _ => (hN ⟨z.proj,hz⟩).elim⟩

#print axioms originalTangentSquare_in_chart
#print axioms originalTangentSquare_continuous
#print axioms original_metricDisk_near_base
#print axioms original_metricDisk_near_compact
end CannasHarness.Smooth.Ch06RiemannianCoordinates

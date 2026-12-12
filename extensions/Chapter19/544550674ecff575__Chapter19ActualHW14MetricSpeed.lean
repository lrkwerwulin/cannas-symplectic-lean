import CannasHarness.Chapter19ActualHW14EnergyClock
import CannasHarness.Chapter06RiemannianActualChartMetric
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-! The squared speed of any smooth path in the original Riemannian
metric is smooth, including the two endpoints with the within derivative.
This bridges a native manifold and the scalar interval arguments. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold Interval

namespace CannasHarness.Smooth.Ch19HW14

open Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => ModelWithCorners.tangent (𝓘(ℝ,E))

/-- The actual quadratic energy over the true tangent bundle. -/
def bookMetricQuadratic (G : SmoothRiemannianMetric E M) (q : TangentBundle IE M) : ℝ :=
  (G.metric q.proj).bilinear q.2 q.2

theorem bookMetricQuadratic_contMDiff (G : SmoothRiemannianMetric E M) :
    ContMDiff IT IR ∞ (bookMetricQuadratic G) := by
  intro q
  let p := q.proj
  let e := trivializationAt E (TangentSpace IE) p
  let c := extChartAt IE p
  have hq : q ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hy : c p ∈ c.target := c.map_source (mem_extChartAt_source (I := IE) p)
  have hloc : ContMDiffAt IE 𝓘(ℝ,E) ∞ c p := contMDiffAt_extChartAt
  have hproj : ContMDiffAt IT IE ∞ (fun z : TangentBundle IE M => z.proj) q :=
    (contMDiff_proj (IB := IE) (F := E) (E := TangentSpace IE)).contMDiffAt
  have hg : ContDiffAt ℝ ∞ (chartGram G p : E → Gram E) (c p) :=
    (chartGram_smooth G p (c p) hy).contDiffAt ((isOpen_extChartAt_target p).mem_nhds hy)
  have hg' : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,Gram E) ∞ (chartGram G p) (c p) := hg.contMDiffAt
  have hC : ContMDiffAt IT 𝓘(ℝ,Gram E) ∞
      (fun z : TangentBundle IE M => chartGram G p (c z.proj)) q :=
    ContMDiffAt.comp (I' := 𝓘(ℝ,E)) (I'' := 𝓘(ℝ,Gram E))
      (f := fun z : TangentBundle IE M => c z.proj) (g := chartGram G p) q hg'
      (hloc.comp q hproj)
  have hv : ContMDiffAt IT 𝓘(ℝ,E) ∞ (fun z : TangentBundle IE M => (e z).2) q :=
    ((e.contMDiffAt_iff (IM := IT) (IB := IE) (n := ∞) (f := id) hq).mp contMDiffAt_id).2
  apply ((hC.clm_apply hv).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hq] with z hz
  have hb : z.proj ∈ e.baseSet := hz
  have hs : z.proj ∈ c.source := by
    simpa only [e,TangentBundle.trivializationAt_baseSet,c,extChartAt_source] using hb
  have hv' : chartFrame p (e z).2 z.proj = z.2 := by
    change e.symmL ℝ z.proj (e z).2 = z.2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb,e.symmL_continuousLinearMapAt hb]
  change (G.metric z.proj).bilinear z.2 z.2 = chartGram G p (c z.proj) (e z).2 (e z).2
  rw [chartGram_apply,c.left_inv hs]
  dsimp only
  rw [hv']

/-- Smoothness of the intrinsic energy density, not an assumption on a
supplied speed function. The proof uses only the native tangent map. -/
theorem bookSpeedSquared_contDiffOn (G : SmoothRiemannianMetric E M)
    (γ : ℝ → M) {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) :
    ContDiffOn ℝ ∞ (bookSpeedSquared G γ a b) (Icc a b) := by
  let w : ℝ → TangentBundle IR ℝ := fun t => ⟨t,(1:ℝ)⟩
  have hw : ContMDiff IR (IR).tangent ∞ w := by
    change ContMDiff IR (IR).tangent ∞
      ((tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm ∘ fun t : ℝ => (t,(1:ℝ)))
    apply (tangentBundleModelSpaceDiffeomorph IR (⊤ : ℕ∞)).symm.contMDiff.comp
    rw [← modelWithCornersSelf_prod]
    exact (show ContDiff ℝ ∞ (fun t : ℝ => (t,(1:ℝ))) by fun_prop).contMDiff
  have hu : UniqueMDiffOn IR (Icc a b) := (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hm := (hγ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hu).comp
    hw.contMDiffOn (show MapsTo w (Icc a b) _ from fun _ hx => hx)
  exact ((bookMetricQuadratic_contMDiff G).comp_contMDiffOn hm).contDiffOn

theorem bookSpeed_continuousOn (G : SmoothRiemannianMetric E M)
    (γ : ℝ → M) {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn IR IE ∞ γ (Icc a b)) :
    ContinuousOn (bookSpeed G γ a b) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn (bookSpeedSquared_contDiffOn G γ hab hγ).continuousOn

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem bookSpeed_pos_of_velocity_ne_zero (G : SmoothRiemannianMetric E M) {γ : ℝ → M}
    {a b t : ℝ} (h : bookVelocity (E := E) γ a b t ≠ 0) :
    0 < bookSpeed G γ a b t :=
  Real.sqrt_pos.2 ((G.metric (γ t)).positive _ h)

theorem bookSpeed_contDiffOn_of_regular (G : SmoothRiemannianMetric E M)
    (γ : ℝ → M) {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn IR IE ∞ γ (Icc a b))
    (hreg : ∀ t ∈ Icc a b, bookVelocity (E := E) γ a b t ≠ 0) :
    ContDiffOn ℝ ∞ (bookSpeed G γ a b) (Icc a b) :=
  (bookSpeedSquared_contDiffOn G γ hab hγ).sqrt
    (fun t ht => ((G.metric (γ t)).positive _ (hreg t ht)).ne')

#print axioms bookMetricQuadratic_contMDiff
#print axioms bookSpeedSquared_contDiffOn
#print axioms bookSpeed_continuousOn
#print axioms bookSpeed_contDiffOn_of_regular

end CannasHarness.Smooth.Ch19HW14

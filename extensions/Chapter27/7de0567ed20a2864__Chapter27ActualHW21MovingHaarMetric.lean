import CannasHarness.Chapter27ActualHW21MetricTangentNaturality
import CannasHarness.Chapter28ActualStockAmbientHaarAverage

/-! Homework 21 (1), the actual Haar-averaged metric on the original
moving tangent bundle. This proves joint smoothness, strict positivity
and invariance, not only the analogous metric on one fixed slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory MeasureTheory.Measure Bundle
open scoped Manifold ContDiff
open LinearMap (BilinForm)
namespace CannasHarness.Smooth.Ch27HW21InvariantMetric
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAmbientHaarAverage

variable {E M K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [Fintype K]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle Iᴹ M
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local instance hw21Measure : MeasurableSpace T := borel T
local instance hw21Borel : BorelSpace T := ⟨rfl⟩
local instance hw21TorusAtlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21TorusManifold : IsManifold Iᵀ ∞ T := standardCircleProductIsManifold K
local notation "μ" => actualStockAmbientProbabilityHaar K

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The previously verified native torus parametric integration is
applied on each actual manifold chart, without assuming a global coordinate system. -/
theorem hw21HaarMean_smooth (F : M × T → ℝ) (hF : ContMDiff ((Iᴹ).prod Iᵀ) Iᴿ ∞ F) :
    ContMDiff Iᴹ Iᴿ ∞ (fun p : M => ∫ g : T, F (p,g) ∂μ) := by
  intro p
  let c := extChartAt Iᴹ p
  let U := c.target
  let f : E × T → ℝ := fun y => F (c.symm y.1,y.2)
  have hU : IsOpen U := isOpen_extChartAt_target p
  have h₁ : ContMDiffOn ((Iᴹ).prod Iᵀ) Iᴹ ∞
      (fun y : E × T => c.symm y.1) (U ×ˢ (univ : Set T)) :=
    (contMDiffOn_extChartAt_symm (I := Iᴹ) p).comp contMDiffOn_fst (fun _ h => h.1)
  have h₂ : ContMDiffOn ((Iᴹ).prod Iᵀ) Iᵀ ∞
      (fun y : E × T => y.2) (U ×ˢ (univ : Set T)) := contMDiffOn_snd
  have hf : ContMDiffOn ((Iᴹ).prod Iᵀ) Iᴿ ∞ f (U ×ˢ (univ : Set T)) :=
    hF.comp_contMDiffOn (h₁.prodMk h₂)
  have ha : ContDiffOn ℝ ∞ (fun y : E => ∫ g : T, f (y,g) ∂μ) U :=
    actualStockAmbientAverage_contDiffOn μ f hU hf
  have hps : p ∈ c.source := mem_extChartAt_source p
  have hpt : c p ∈ U := c.map_source hps
  have hc : ContMDiffAt Iᴹ Iᴹ ∞ c p := contMDiffAt_extChartAt
  have hd : ContDiffAt ℝ ∞ (fun y : E => ∫ g : T, f (y,g) ∂μ) (c p) :=
    (ha (c p) hpt).contDiffAt (hU.mem_nhds hpt)
  apply (hd.contMDiffAt.comp p hc).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source p).mem_nhds hps] with q hq
  change (∫ g : T, F (q,g) ∂μ) = ∫ g : T, F (c.symm (c q),g) ∂μ
  rw [c.left_inv hq]

/-- The literal pullback of the original metric by a torus element:
both vectors live at the true moved base point. -/
def hw21MetricPull (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (g : T) (p : M) : BilinForm ℝ E :=
  let d := (mfderiv Iᴹ Iᴹ (ψ.action g) p).toLinearMap
  (G.metric (ψ.action g p)).bilinear.comp d d

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw21MetricPull_square (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (g : T) (p : M) (v : E) :
    hw21MetricPull ψ G g p v v =
      hw21MetricSquare G (hw21TangentAction ψ (⟨p,v⟩,g)) := by
  rw [hw21TangentAction_eq]
  rfl

theorem hw21MetricPull_square_jointSmooth (ψ : SmoothAction D T E M)
    (G : SmoothRiemannianMetric E M) (X : SmoothVectorField E M) :
    ContMDiff ((Iᴹ).prod Iᵀ) Iᴿ ∞
      (fun q : M × T => hw21MetricPull ψ G q.2 q.1 (X.atPoint q.1) (X.atPoint q.1)) := by
  have h : ContMDiff ((Iᴹ).prod Iᵀ) (((Iᴹ).tangent).prod Iᵀ) ∞
      (fun q : M × T => ((⟨q.1,X.atPoint q.1⟩ : TB),q.2)) :=
    (X.smooth.comp contMDiff_fst).prodMk contMDiff_snd
  have hs := (hw21MetricSquare_smooth G).comp ((hw21TangentAction_smooth ψ).comp h)
  have he :
      (fun q : M × T => hw21MetricPull ψ G q.2 q.1 (X.atPoint q.1) (X.atPoint q.1)) =
        hw21MetricSquare G ∘ hw21TangentAction ψ ∘ fun q : M × T =>
          ((⟨q.1,X.atPoint q.1⟩ : TB),q.2) :=
    funext fun q => hw21MetricPull_square ψ G q.2 q.1 (X.atPoint q.1)
  rw [he]
  exact hs

theorem hw21MetricPull_continuous (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) (u v : E) :
    Continuous (fun g : T => hw21MetricPull ψ G g p u v) := by
  have hc (w : E) : Continuous (fun g : T => hw21MetricPull ψ G g p w w) := by
    simp_rw [hw21MetricPull_square ψ G _ p w]
    exact (hw21MetricSquare_smooth G).continuous.comp
      ((hw21TangentAction_smooth ψ).continuous.comp (continuous_const.prodMk continuous_id))
  have hE (g : T) : hw21MetricPull ψ G g p u v =
      (hw21MetricPull ψ G g p (u+v) (u+v) - hw21MetricPull ψ G g p u u -
        hw21MetricPull ψ G g p v v) / 2 := by
    let B := hw21MetricPull ψ G g p
    have sym : B u v = B v u := (G.metric (ψ.action g p)).symmetric _ _
    change B u v = (B (u+v) (u+v) - B u u - B v v) / 2
    simp only [map_add,LinearMap.add_apply]
    rw [← sym]
    ring
  exact (((hc (u+v)).sub (hc u)).sub (hc v) |>.div_const (2 : ℝ)).congr
    (fun g => (hE g).symm)

private theorem hw21MetricPull_integrable (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) (u v : E) : Integrable (fun g : T => hw21MetricPull ψ G g p u v) μ :=
  (hw21MetricPull_continuous ψ G p u v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The true integral in every tangent fiber, rather than a specified
invariant metric or an average on just one fixed representation. -/
def hw21HaarBilin (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) : BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v => ∫ g : T, hw21MetricPull ψ G g p u v ∂μ)
    (by
      intro x y z
      simp_rw [map_add,LinearMap.add_apply]
      exact integral_add (hw21MetricPull_integrable ψ G p x z) (hw21MetricPull_integrable ψ G p y z))
    (by intro t x y; simp_rw [map_smul,LinearMap.smul_apply]; exact integral_smul t _)
    (by
      intro x y z
      simp_rw [map_add]
      exact integral_add (hw21MetricPull_integrable ψ G p x y) (hw21MetricPull_integrable ψ G p x z))
    (by intro t x y; simp_rw [map_smul]; exact integral_smul t _)

theorem hw21HaarBilin_eval (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) (u v : E) :
    hw21HaarBilin ψ G p u v = ∫ g : T, hw21MetricPull ψ G g p u v ∂μ := rfl

theorem hw21HaarBilin_positive (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) (v : E) (hv : v ≠ 0) : 0 < hw21HaarBilin ψ G p v v := by
  let f (g : T) := hw21MetricPull ψ G g p v v
  have hC : Continuous f := hw21MetricPull_continuous ψ G p v v
  obtain ⟨g,_hg,hMin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ:Set T).Nonempty)
    hC.continuousOn
  have hs : mfderiv Iᴹ Iᴹ (ψ.action g) p v ≠ 0 := by
    intro hz
    exact hv ((hw21ActionDerivative_injective ψ g p) (hz.trans (map_zero _).symm))
  have hp : 0 < f g := (G.metric (ψ.action g p)).positive _ hs
  have hle : (∫ _ : T, f g ∂μ) ≤ ∫ t : T, f t ∂μ :=
    integral_mono (integrable_const _) (hw21MetricPull_integrable ψ G p v v)
      (fun t => hMin (mem_univ t))
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hle
  exact hp.trans_le hle

/-- The original normalized Haar average of the seed metric is globally
smooth in the original native smooth-Riemannian-metric sense. -/
def hw21HaarMetric (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M) :
    SmoothRiemannianMetric E M where
  metric p :=
    show PositiveInnerProduct E from
      ⟨hw21HaarBilin (E := E) ψ G p,
        fun u v => integral_congr_ae (Eventually.of_forall (fun g =>
          (G.metric (ψ.action g p)).symmetric
            (mfderiv Iᴹ Iᴹ (ψ.action g) p u) (mfderiv Iᴹ Iᴹ (ψ.action g) p v))),
        hw21HaarBilin_positive (E := E) ψ G p⟩
  smooth X := hw21HaarMean_smooth (E := E) _ (hw21MetricPull_square_jointSmooth ψ G X)

theorem hw21HaarMetric_eval (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (p : M) (u v : E) :
    ((hw21HaarMetric ψ G).metric p).bilinear u v =
      ∫ g : T, (G.metric (ψ.action g p)).bilinear
        (mfderiv Iᴹ Iᴹ (ψ.action g) p u) (mfderiv Iᴹ Iᴹ (ψ.action g) p v) ∂μ := rfl

private def hw21Derivative (ψ : SmoothAction D T E M) (g : T) (p : M) : E →L[ℝ] E :=
  mfderiv Iᴹ Iᴹ (ψ.action g) p

private def hw21MetricPair (G : SmoothRiemannianMetric E M) (p : M) (u v : E) : ℝ :=
  (G.metric p).bilinear u v

/-- Every actual group element preserves the actual averaged metric,
using the native derivative chain rule and true normalized Haar translation. -/
theorem hw21HaarMetric_invariant (ψ : SmoothAction D T E M) (G : SmoothRiemannianMetric E M)
    (h : T) (p : M) (u v : E) :
    ((hw21HaarMetric ψ G).metric (ψ.action h p)).bilinear
      (mfderiv Iᴹ Iᴹ (ψ.action h) p u) (mfderiv Iᴹ Iᴹ (ψ.action h) p v) =
        ((hw21HaarMetric ψ G).metric p).bilinear u v := by
  change hw21HaarBilin ψ G (ψ.action h p) (hw21Derivative ψ h p u) (hw21Derivative ψ h p v) =
    hw21HaarBilin ψ G p u v
  rw [hw21HaarBilin_eval,hw21HaarBilin_eval]
  have ht (g : T) :
      hw21MetricPull ψ G g (ψ.action h p) (hw21Derivative ψ h p u) (hw21Derivative ψ h p v) =
        hw21MetricPull ψ G (h*g) p u v := by
    have he (x : E) : hw21Derivative ψ (g*h) p x =
        hw21Derivative ψ g (ψ.action h p) (hw21Derivative ψ h p x) :=
      hw21ActionDerivative_mul ψ g h p x
    calc
      _ = hw21MetricPull ψ G (g*h) p u v := by
        change hw21MetricPair G (ψ.action g (ψ.action h p))
          (hw21Derivative ψ g (ψ.action h p) (hw21Derivative ψ h p u))
          (hw21Derivative ψ g (ψ.action h p) (hw21Derivative ψ h p v)) =
          hw21MetricPair G (ψ.action (g*h) p) (hw21Derivative ψ (g*h) p u) (hw21Derivative ψ (g*h) p v)
        rw [ψ.mul g h,he u,he v]
      _ = _ := by rw [mul_comm g h]
  simp_rw [ht]
  exact actualStockAmbientHaar_integral_mul_left (fun g : T => hw21MetricPull ψ G g p u v) h

#print axioms hw21HaarMean_smooth
#print axioms hw21MetricPull_square_jointSmooth
#print axioms hw21HaarBilin_positive
#print axioms hw21HaarMetric
#print axioms hw21HaarMetric_eval
#print axioms hw21HaarMetric_invariant
end CannasHarness.Smooth.Ch27HW21InvariantMetric

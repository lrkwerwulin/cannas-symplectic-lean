import CannasHarness.HW23ActualCircleHaarMetricInput

/-! The connection on the same moving native tangent bundle. It is
constructed from the true Haar-averaged smooth seed metric, not supplied
as smooth, invariant, or normalized. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 65000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates
open Smooth.Ch27HW21InvariantMetric

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "TB" => TangentBundle IM M
local notation "X" => circleOrbitField IM M

omit [FiniteDimensional ℝ E] [T2Space M] in
def hw23OrbitMetricPair (G : SmoothRiemannianMetric E M) (x : TB) : ℝ :=
  (G.metric x.proj).bilinear (X x.proj) x.2

/-- Actual smooth pairing of the original spatial orbit generator and a
moving tangent vector. No globally fixed tangent trivialization is used. -/
theorem hw23OrbitMetricPair_smooth (G : SmoothRiemannianMetric E M)
    (ht : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    ContMDiff (IM).tangent IR ∞ (hw23OrbitMetricPair G) := by
  intro z
  let p := z.proj
  let c := extChartAt IM p
  let e := trivializationAt E (TangentSpace IM) p
  let V : M → TB := fun q => ⟨q,X q⟩
  have hps : p ∈ c.source := mem_extChartAt_source p
  have hbase : ContMDiffAt (IM).tangent IM ∞ (fun x : TB => x.proj) z :=
    Bundle.contMDiffAt_proj (IB := IM) (TangentSpace IM)
  have hc : ContMDiffAt IM IM ∞ c p := contMDiffAt_extChartAt
  have hg0 : ContDiffAt ℝ ∞ (chartGram G p) (c p) :=
    (chartGram_smooth G p (c p) (c.map_source hps)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hps))
  have hG : ContMDiffAt IM 𝓘(ℝ,Gram E) ∞ (chartGram G p) (c p) := hg0.contMDiffAt
  have hG' := hG.comp z (hc.comp z hbase)
  have he : z ∈ e.source := by
    change p ∈ (chartAt E p).source
    exact mem_chart_source E p
  have heX : V p ∈ e.source := he
  have he' : ContMDiffAt (IM).tangent ((IM).prod IM) ∞ e z :=
    (e.contMDiffOn (IB := IM) z he).contMDiffAt (e.open_source.mem_nhds he)
  have heX' : ContMDiffAt (IM).tangent ((IM).prod IM) ∞ e (V p) :=
    (e.contMDiffOn (IB := IM) (V p) heX).contMDiffAt (e.open_source.mem_nhds heX)
  have hX : ContMDiffAt (IM).tangent (IM).tangent ∞ (fun x : TB => V x.proj) z :=
    (circleOrbitField_smooth IM M ht).contMDiffAt.comp z hbase
  have hsnd : ContMDiff ((IM).prod IM) IM ∞ (@Prod.snd M E) := contMDiff_snd
  have hV₁ : ContMDiffAt (IM).tangent IM ∞ (fun x : TB => (e (V x.proj)).2) z :=
    hsnd.contMDiffAt.comp z (heX'.comp z hX)
  have hV₂ : ContMDiffAt (IM).tangent IM ∞ (fun x : TB => (e x).2) z :=
    hsnd.contMDiffAt.comp z he'
  have hQ := (hG'.clm_apply hV₁).clm_apply hV₂
  apply hQ.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with x hx
  have hb : x.proj ∈ e.baseSet := hx
  have hbs : x.proj ∈ c.source := by
    have h' : x.proj ∈ (chartAt E p).source := hb
    simpa only [c,extChartAt_source] using h'
  change hw23OrbitMetricPair G x =
    chartGram G p (c x.proj) (e (V x.proj)).2 (e x).2
  rw [chartGram_apply G p, c.left_inv hbs]
  change hw23OrbitMetricPair G x = (G.metric x.proj).bilinear
    ((e.symmL ℝ x.proj) (e (V x.proj)).2) ((e.symmL ℝ x.proj) (e x).2)
  have hv' : (e.symmL ℝ x.proj) (e x).2 = x.2 := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb,e.symmL_continuousLinearMapAt hb]
  have hX' : (e.symmL ℝ x.proj) (e (V x.proj)).2 = X x.proj := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb,e.symmL_continuousLinearMapAt hb]
  rw [hv',hX']
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Fiberwise real-linear normalized covector; the normalization theorem
requires precisely that the actual orbit field is nonzero there. -/
def hw23NormalizedMetricCovector (G : SmoothRiemannianMetric E M) (p : M) :
    TangentSpace IM p →ₗ[ℝ] ℝ :=
  ((G.metric p).bilinear (X p) (X p))⁻¹ • (G.metric p).bilinear (X p)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw23NormalizedMetricCovector_apply (G : SmoothRiemannianMetric E M)
    (p : M) (v : TangentSpace IM p) :
    hw23NormalizedMetricCovector G p v =
      (G.metric p).bilinear (X p) v / (G.metric p).bilinear (X p) (X p) := by
  simp [hw23NormalizedMetricCovector,div_eq_mul_inv,smul_eq_mul,mul_comm]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw23NormalizedMetricCovector_at_generator (G : SmoothRiemannianMetric E M)
    (p : M) (hn : X p ≠ 0) : hw23NormalizedMetricCovector G p (X p) = 1 := by
  rw [hw23NormalizedMetricCovector_apply,div_self ((G.metric p).positive _ hn).ne']

theorem hw23NormalizedMetricCovector_smoothOn (G : SmoothRiemannianMetric E M)
    (ht : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) :
    ContMDiffOn (IM).tangent IR ∞
      (fun x : TB => hw23NormalizedMetricCovector G x.proj x.2)
      {x : TB | X x.proj ≠ 0} := by
  intro z hz
  have hh : ContMDiff (IM).tangent IR ∞
      (fun x : TB => hw21MetricSquare G ⟨x.proj, X x.proj⟩) :=
    (hw21MetricSquare_smooth G).comp ((circleOrbitField_smooth IM M ht).comp
      (Bundle.contMDiff_proj (IB := IM) (TangentSpace IM)))
  have hpos : 0 < hw21MetricSquare G ⟨z.proj, X z.proj⟩ :=
    (G.metric z.proj).positive _ hz
  let f : ℝ × ℝ → ℝ := fun xy => xy.1 / xy.2
  have hd0 : ContDiffAt ℝ ∞ f
      (hw23OrbitMetricPair G z,hw21MetricSquare G ⟨z.proj,X z.proj⟩) := by
    exact contDiffAt_fst.div contDiffAt_snd hpos.ne'
  have hd1 : ContMDiffAt ((IR).prod IR) IR ∞ f
      (hw23OrbitMetricPair G z,hw21MetricSquare G ⟨z.proj,X z.proj⟩) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact hd0.contMDiffAt
  have hd := hd1.comp z ((hw23OrbitMetricPair_smooth G ht).contMDiffAt.prodMk
    (hh.contMDiffAt (x := z)))
  have e : (fun x : TB => hw23NormalizedMetricCovector G x.proj x.2) =
      fun x : TB => hw23OrbitMetricPair G x / hw21MetricSquare G ⟨x.proj,X x.proj⟩ :=
    funext fun x => hw23NormalizedMetricCovector_apply G x.proj x.2
  rw [e]
  exact hd.contMDiffWithinAt

theorem hw23NormalizedHaarCovector_invariant
    (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (z : Circle) (p : M) (v : TangentSpace IM p) :
    hw23NormalizedMetricCovector (hw23CircleHaarMetric h G) (z • p)
        (mfderiv IM IM (fun a : M => z • a) p v) =
      hw23NormalizedMetricCovector (hw23CircleHaarMetric h G) p v := by
  let A := fun a : M => z • a
  let d := mfderiv IM IM A p
  have hX : d (X p) = X (z • p) := circleOrbitField_related IM M
    (hw23StockCircle_time_smooth h)
    (fun k => (hw23StockCircle_element_smooth h k).mdifferentiable (by simp)) z p
  rw [hw23NormalizedMetricCovector_apply,hw23NormalizedMetricCovector_apply]
  change ((hw23CircleHaarMetric h G).metric (z•p)).bilinear (X (z•p)) (d v) /
      ((hw23CircleHaarMetric h G).metric (z•p)).bilinear (X (z•p)) (X (z•p)) =
    ((hw23CircleHaarMetric h G).metric p).bilinear (X p) v /
      ((hw23CircleHaarMetric h G).metric p).bilinear (X p) (X p)
  rw [← hX]
  exact congrArg₂ (· / ·) (hw23CircleHaarMetric_invariant h G z p (X p) v)
    (hw23CircleHaarMetric_invariant h G z p (X p) (X p))

#print axioms hw23OrbitMetricPair_smooth
#print axioms hw23NormalizedMetricCovector_apply
#print axioms hw23NormalizedMetricCovector_at_generator
#print axioms hw23NormalizedMetricCovector_smoothOn
#print axioms hw23NormalizedHaarCovector_invariant

end CannasHarness.HW23

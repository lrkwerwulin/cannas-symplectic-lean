import CannasHarness.Chapter06RiemannianActualChartMetric
import CannasHarness.Chapter29StandardCircleProductManifold
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Transport of the original metric evaluation along the actual smooth
torus tangent action, jointly in the moving base point and torus parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch27HW21InvariantMetric
open Ch06RiemannianCoordinates CannasHarness.Chapter29StandardCircleProductManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)
local notation "TB" => TangentBundle Iᴹ M

/-- Literal squared length, on the whole native tangent bundle. -/
def hw21MetricSquare (G : SmoothRiemannianMetric E M) (x : TB) : ℝ :=
  (G.metric x.proj).bilinear x.2 x.2

theorem hw21MetricSquare_smooth (G : SmoothRiemannianMetric E M) :
    ContMDiff (Iᴹ.tangent) Iᴿ ∞ (hw21MetricSquare G) := by
  intro z
  let p := z.proj
  let c := extChartAt Iᴹ p
  let e := trivializationAt E (TangentSpace Iᴹ) p
  have hps : p ∈ c.source := mem_extChartAt_source p
  have hbase : ContMDiffAt (Iᴹ).tangent Iᴹ ∞ (fun x : TB => x.proj) z :=
    Bundle.contMDiffAt_proj (IB := Iᴹ) (TangentSpace Iᴹ)
  have hc : ContMDiffAt Iᴹ Iᴹ ∞ c p := contMDiffAt_extChartAt
  have hce : ContMDiffAt (Iᴹ).tangent Iᴹ ∞ (fun x : TB => c x.proj) z := hc.comp z hbase
  have hg0 : ContDiffAt ℝ ∞ (chartGram G p) (c p) :=
    (chartGram_smooth G p (c p) (c.map_source hps)).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (c.map_source hps))
  have hG : ContMDiffAt Iᴹ 𝓘(ℝ,Gram E) ∞ (chartGram G p) (c p) := hg0.contMDiffAt
  have hG' := hG.comp z hce
  have he : z ∈ e.source := by
    change p ∈ (chartAt E p).source
    exact mem_chart_source E p
  have he' : ContMDiffAt (Iᴹ).tangent (Iᴹ.prod Iᴹ) ∞ e z :=
    (e.contMDiffOn (IB := Iᴹ) z he).contMDiffAt (e.open_source.mem_nhds he)
  have hV : ContMDiffAt (Iᴹ).tangent Iᴹ ∞ (fun x : TB => (e x).2) z :=
    (contMDiff_snd : ContMDiff (Iᴹ.prod Iᴹ) Iᴹ ∞ (@Prod.snd M E)).contMDiffAt.comp z he'
  have hQ := (hG'.clm_apply hV).clm_apply hV
  apply hQ.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with x hx
  have hb : x.proj ∈ e.baseSet := hx
  have hbs : x.proj ∈ c.source := by
    have hb' : x.proj ∈ (chartAt E p).source := hb
    simpa only [c,extChartAt_source] using hb'
  change hw21MetricSquare G x = chartGram G p (c x.proj) (e x).2 (e x).2
  rw [chartGram_apply G p, c.left_inv hbs]
  change hw21MetricSquare G x =
    (G.metric x.proj).bilinear ((e.symmL ℝ x.proj) (e x).2) ((e.symmL ℝ x.proj) (e x).2)
  have hVeq : (e.symmL ℝ x.proj) (e x).2 = x.2 := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hb, e.symmL_continuousLinearMapAt hb]
  rw [hVeq]
  rfl

variable {K : Type} [Fintype K]
local notation "T" => (K → Circle)
local notation "D" => CircleProductModel K
local notation "Iᵀ" => 𝓘(ℝ,D)
local instance hw21Atlas : ChartedSpace D T := standardCircleProductChartedSpace K
local instance hw21Manifold : IsManifold Iᵀ ∞ T := standardCircleProductIsManifold K

/-- The actual action in basepoint-first order. -/
def hw21BaseAction (ψ : SmoothAction D T E M) (x : M × T) : M := ψ.action x.2 x.1

omit [FiniteDimensional ℝ E] [IsManifold Iᴹ ∞ M] [T2Space M] in
theorem hw21BaseAction_smooth (ψ : SmoothAction D T E M) :
    ContMDiff (Iᴹ.prod Iᵀ) Iᴹ ∞ (hw21BaseAction ψ) :=
  ψ.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)

omit [FiniteDimensional ℝ E] [IsManifold Iᴹ ∞ M] [T2Space M] in
theorem hw21ActionElement_smooth (ψ : SmoothAction D T E M) (g : T) :
    ContMDiff Iᴹ Iᴹ ∞ (ψ.action g) := by
  have h : ContMDiff Iᴹ (Iᵀ.prod Iᴹ) ∞ (fun q : M => (g,q)) :=
    (contMDiff_const : ContMDiff Iᴹ Iᵀ ∞ (fun _ : M => g)).prodMk contMDiff_id
  exact ψ.smooth.comp h

/-- Actual moving tangent lift, using the bundled derivative of the
full action applied to the fiber vector and the zero parameter vector. -/
def hw21TangentAction (ψ : SmoothAction D T E M) (x : TB × T) : TB :=
  tangentMap (Iᴹ.prod Iᵀ) Iᴹ (hw21BaseAction ψ)
    ((equivTangentBundleProd Iᴹ M Iᵀ T).symm (x.1, ⟨x.2,0⟩))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem hw21TangentAction_smooth (ψ : SmoothAction D T E M) :
    ContMDiff (Iᴹ.tangent.prod Iᵀ) (Iᴹ).tangent ∞ (hw21TangentAction ψ) := by
  let Z : T → TangentBundle Iᵀ T := Bundle.zeroSection D (TangentSpace Iᵀ)
  have hz : ContMDiff Iᵀ (Iᵀ).tangent ∞ Z := Bundle.contMDiff_zeroSection ℝ (TangentSpace Iᵀ)
  have hpair : ContMDiff (Iᴹ.tangent.prod Iᵀ) (Iᴹ.tangent.prod (Iᵀ).tangent) ∞
      (fun x : TB × T => (x.1,Z x.2)) :=
    contMDiff_fst.prodMk (hz.comp contMDiff_snd)
  have hin : ContMDiff (Iᴹ.tangent.prod Iᵀ) (Iᴹ.prod Iᵀ).tangent ∞
      (fun x : TB × T => (equivTangentBundleProd Iᴹ M Iᵀ T).symm (x.1,Z x.2)) :=
    contMDiff_equivTangentBundleProd_symm.comp hpair
  exact ((hw21BaseAction_smooth ψ).contMDiff_tangentMap (m := ∞) (by simp)).comp hin

omit [FiniteDimensional ℝ E] [IsManifold Iᴹ ∞ M] [T2Space M] in
theorem hw21TangentAction_eq (ψ : SmoothAction D T E M) (x : TB) (g : T) :
    hw21TangentAction ψ (x,g) =
      ⟨ψ.action g x.proj,mfderiv Iᴹ Iᴹ (ψ.action g) x.proj x.2⟩ := by
  let ins : M → M × T := fun p => (p,g)
  have hs : MDifferentiableAt Iᴹ (Iᴹ.prod Iᵀ) ins x.proj :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have ha := (hw21BaseAction_smooth ψ).mdifferentiableAt (x := ins x.proj) (by simp)
  have h := tangentMap_comp_at (I := Iᴹ) (I' := (Iᴹ).prod Iᵀ) (I'' := Iᴹ) (f := ins)
    (g := hw21BaseAction ψ) x ha hs
  rw [tangentMap_prod_left] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [IsManifold Iᴹ ∞ M] [T2Space M] in
theorem hw21ActionDerivative_mul (ψ : SmoothAction D T E M) (g h : T) (p : M) (v : E) :
    mfderiv Iᴹ Iᴹ (ψ.action (g*h)) p v =
      mfderiv Iᴹ Iᴹ (ψ.action g) (ψ.action h p) (mfderiv Iᴹ Iᴹ (ψ.action h) p v) := by
  have e : ψ.action (g*h) = ψ.action g ∘ ψ.action h := funext (ψ.mul g h)
  rw [e, mfderiv_comp p
    ((hw21ActionElement_smooth ψ g).mdifferentiableAt (by simp))
    ((hw21ActionElement_smooth ψ h).mdifferentiableAt (by simp))]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold Iᴹ ∞ M] [T2Space M] in
theorem hw21ActionDerivative_injective (ψ : SmoothAction D T E M) (g : T) (p : M) :
    Function.Injective (mfderiv Iᴹ Iᴹ (ψ.action g) p) := by
  refine Function.LeftInverse.injective (g := mfderiv Iᴹ Iᴹ (ψ.action g⁻¹) (ψ.action g p)) ?_
  intro v
  rw [← hw21ActionDerivative_mul ψ g⁻¹ g p,inv_mul_cancel]
  have h : ψ.action 1 = id := funext ψ.one
  rw [h,mfderiv_id]
  rfl

#print axioms hw21MetricSquare_smooth
#print axioms hw21TangentAction_smooth
#print axioms hw21TangentAction_eq
#print axioms hw21ActionDerivative_mul
#print axioms hw21ActionDerivative_injective
end CannasHarness.Smooth.Ch27HW21InvariantMetric
